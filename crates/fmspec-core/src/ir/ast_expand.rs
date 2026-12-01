//! `define_ast` の定義の展開（仕様と検査）。
//!
//! 宣言の記録は、Prismの構文木を機械的に写した射影である（[`crate::ir::ast`]）。式ブロックの中の、受け手もブロックも
//! 持たない `名前(引数, ...)` の呼び出しで、名前が `define_ast` の定義の名前であるものは、定義の本体の式に引数を
//! 代入した式を表す。ここでは、その展開を、展開の前の木と後の木の関係 [`expands`] として定める。
//!
//! - 定義は `{"name": 名前, "parameters": [引数の名前, ...], "body": 式}` で、記録の `"definitions"` に並ぶ
//! - 定義の本体は、それより前の定義だけを呼べる。本体を、それより前の定義で展開してから引数を代入するので、展開は
//!   （定義の数, 木）の順で減り、停止する
//! - 本体は閉じている（[`closed`]）。参照できるのは、定義の引数と、本体の中のブロックの引数だけである。
//!   Rubyの定数は、`Set[...]` の受け手の `Set` だけを書ける
//! - 代入で名前が捕まらない（[`hygienic`]）。本体の中のブロックの引数は、定義の引数とも、代入する引数の木に現れる
//!   どの名前とも重ならない
//!
//! 展開した木は、展開の前の木と同じく、[`crate::ir::ast::ast_rel`] でIRと照らす。

#[cfg(verus_keep_ghost)]
use crate::ir::ast::{name_of, str_list};
use crate::ir::ast_check::name_of_exec;
#[cfg(verus_keep_ghost)]
use crate::ir::ir::{lemma_arr_dec, lemma_get_dec, lemma_one_dec};
#[cfg(verus_keep_ghost)]
use crate::ir::ir_json::{arr, get, index_of, one, str_of, strs};
use crate::ir::ir_json::{arr_exec, chars_eq, copy_chars, eqk, get_exec};
use crate::ir::ir_json::{index_of_exec, one_exec, str_exec, Json, Member};
use vstd::prelude::*;

verus! {

// ---- 仕様 ----

/// 2つの木が同じである。文字列は中身で比べる。代入では、引数の木をこの関係で写す。
pub open spec fn same(a: Json, x: Json) -> bool
    decreases a,
    via same_dec
{
    match (a, x) {
        (Json::Null, Json::Null) => true,
        (Json::Bool(p), Json::Bool(q)) => p == q,
        (Json::Int(m), Json::Int(n)) => m == n,
        (Json::Str(s), Json::Str(t)) => s@ == t@,
        (Json::Other, Json::Other) => true,
        (Json::Arr(xs), Json::Arr(ys)) => xs@.len() == ys@.len() && forall|i: int|
            0 <= i < xs@.len() ==> same(#[trigger] xs@[i], ys@[i]),
        (Json::Obj(ms), Json::Obj(ns)) => ms@.len() == ns@.len() && forall|i: int|
            0 <= i < ms@.len() ==> (#[trigger] ms@[i]).key@ == ns@[i].key@ && same(ms@[i].value, ns@[i].value),
        _ => false,
    }
}

/// ローカル変数の参照 `{"local": 名前}` なら、その名前。
pub open spec fn local_name(t: Json) -> Option<Seq<char>> {
    match one(t) {
        Some((k, v)) => if k == "local"@ {
            str_of(v)
        } else {
            None
        },
        None => None,
    }
}

/// `t` の中のローカル変数の参照 `ps[j]` を、すべて `eas[j]` に置き換えた木が `x` である。
pub open spec fn substituted(t: Json, ps: Seq<Seq<char>>, eas: Seq<Json>, x: Json) -> bool
    decreases t,
    via substituted_dec
{
    match local_name(t) {
        Some(w) if index_of(ps, w) is Some => {
            let j = index_of(ps, w)->Some_0;
            0 <= j < eas.len() && same(eas[j], x)
        },
        _ => match (t, x) {
            (Json::Arr(xs), Json::Arr(ys)) => xs@.len() == ys@.len() && forall|i: int|
                0 <= i < xs@.len() ==> substituted(#[trigger] xs@[i], ps, eas, ys@[i]),
            (Json::Obj(ms), Json::Obj(ns)) => ms@.len() == ns@.len() && forall|i: int|
                0 <= i < ms@.len() ==> (#[trigger] ms@[i]).key@ == ns@[i].key@ && substituted(
                    ms@[i].value,
                    ps,
                    eas,
                    ns@[i].value,
                ),
            _ => same(t, x),
        },
    }
}

/// ブロック `{"block": {"parameters": [...], "body": [...]}}` なら、その引数の名前と本体。
pub open spec fn block_parts(t: Json) -> Option<(Seq<Seq<char>>, Json)> {
    match one(t) {
        Some((k, b)) => if k == "block"@ {
            match (get(b, "parameters"@), get(b, "body"@)) {
                (Some(p), Some(body)) => match str_list(p) {
                    Some(ps) => Some((ps, body)),
                    None => None,
                },
                _ => None,
            }
        } else {
            None
        },
        None => None,
    }
}

/// `t` は、名前の列 `scope` のもとで閉じている。ローカル変数の参照は `scope` か、それを囲むブロックの引数の名前で、
/// Rubyの定数は `Set` だけである。
pub open spec fn closed(t: Json, scope: Seq<Seq<char>>) -> bool
    decreases t,
    via closed_dec
{
    match one(t) {
        Some((k, v)) if k == "local"@ => str_of(v) matches Some(w) && scope.contains(w),
        Some((k, v)) if k == "constant"@ => str_of(v) == Some("Set"@),
        Some((k, b)) if k == "block"@ => block_parts(t) matches Some((ps, body)) && closed(body, scope + ps),
        _ => match t {
            Json::Arr(xs) => forall|i: int| 0 <= i < xs@.len() ==> closed(#[trigger] xs@[i], scope),
            Json::Obj(ms) => forall|i: int| 0 <= i < ms@.len() ==> closed((#[trigger] ms@[i]).value, scope),
            _ => true,
        },
    }
}

/// `t` の中のどこかのブロックが、名前 `w` を引数にする。
pub open spec fn binds(t: Json, w: Seq<char>) -> bool
    decreases t,
    via binds_dec
{
    (block_parts(t) matches Some((ps, _)) && ps.contains(w)) || match t {
        Json::Arr(xs) => exists|i: int| 0 <= i < xs@.len() && binds(#[trigger] xs@[i], w),
        Json::Obj(ms) => exists|i: int| 0 <= i < ms@.len() && binds((#[trigger] ms@[i]).value, w),
        _ => false,
    }
}

/// `t` の中に、名前 `w` のローカル変数の参照がある。
pub open spec fn mentions(t: Json, w: Seq<char>) -> bool
    decreases t,
    via mentions_dec
{
    local_name(t) == Some(w) || match t {
        Json::Arr(xs) => exists|i: int| 0 <= i < xs@.len() && mentions(#[trigger] xs@[i], w),
        Json::Obj(ms) => exists|i: int| 0 <= i < ms@.len() && mentions((#[trigger] ms@[i]).value, w),
        _ => false,
    }
}

/// 本体 `eb` に、引数の名前 `ps` へ木 `eas` を代入しても、名前が捕まらない。`eb` のブロックの引数の名前は、
/// `ps` とも、`eas` に現れるどの名前とも重ならない。
pub open spec fn hygienic(eb: Json, ps: Seq<Seq<char>>, eas: Seq<Json>) -> bool {
    forall|w: Seq<char>|
        #[trigger] binds(eb, w) ==> !ps.contains(w) && forall|j: int| 0 <= j < eas.len() ==> !mentions(#[trigger] eas[j], w)
}

/// 受け手もブロックも持たない呼び出しなら、その名前と引数の配列。
pub open spec fn call_parts(a: Json) -> Option<(Seq<char>, Json)> {
    match one(a) {
        Some((k, c)) => if k == "call"@ && get(c, "receiver"@) == Some(Json::Null) && get(c, "block"@) == Some(Json::Null)
            && get(c, "safe_navigation"@) == Some(Json::Bool(false)) {
            match (get(c, "name"@), get(c, "arguments"@)) {
                (Some(n), Some(aj)) => match str_of(n) {
                    Some(f) => if arr(aj) is Some {
                        Some((f, aj))
                    } else {
                        None
                    },
                    None => None,
                },
                _ => None,
            }
        } else {
            None
        },
        None => None,
    }
}

/// 定義の名前の列。
pub open spec fn def_names(defs: Seq<Json>) -> Seq<Seq<char>> {
    defs.map_values(|d: Json| name_of(d))
}

/// 定義 `defs` のどれかの呼び出しなら、その定義の位置（同じ名前なら最初のもの）と引数の列。
pub open spec fn def_call(a: Json, defs: Seq<Json>) -> Option<(nat, Seq<Json>)> {
    match call_parts(a) {
        Some((f, aj)) => match index_of(def_names(defs), f) {
            Some(i) => Some((i as nat, arr(aj)->Some_0)),
            None => None,
        },
        None => None,
    }
}

/// 定義の引数の名前と本体。
pub open spec fn def_parts(d: Json) -> Option<(Seq<Seq<char>>, Json)> {
    match (get(d, "parameters"@), get(d, "body"@)) {
        (Some(p), Some(body)) => match str_list(p) {
            Some(ps) => Some((ps, body)),
            None => None,
        },
        _ => None,
    }
}

/// `x` は、`a` の中の定義 `defs` の呼び出しを、すべて展開した木である。
///
/// `i` 番目の定義の呼び出し `f(a1, ...)` は、本体を最初の `i` 個の定義で展開した木 `eb` の、引数の名前に、
/// 各引数を展開した木 `eas` を代入した木を表す。`eb` は閉じていて（[`closed`]）、代入で名前が捕まらない
/// （[`hygienic`]）。呼び出しでない節点は、同じ形のまま子を展開する。
pub open spec fn expands(a: Json, x: Json, defs: Seq<Json>) -> bool
    decreases defs.len(), a, 1nat,
    via expands_dec
{
    match def_call(a, defs) {
        Some((i, args)) => i < defs.len() && (def_parts(defs[i as int]) matches Some((ps, body)) && args.len() == ps.len()
            && exists|eb: Json, eas: Seq<Json>| #[trigger] witness(eb, eas) && expands_call(a, defs, i, args, ps, body, eb, eas, x)),
        None => match (a, x) {
            (Json::Arr(xs), Json::Arr(ys)) => xs@.len() == ys@.len() && forall|i: int|
                0 <= i < xs@.len() ==> expands(#[trigger] xs@[i], ys@[i], defs),
            (Json::Obj(ms), Json::Obj(ns)) => ms@.len() == ns@.len() && forall|i: int|
                0 <= i < ms@.len() ==> (#[trigger] ms@[i]).key@ == ns@[i].key@ && expands(ms@[i].value, ns@[i].value, defs),
            _ => same(a, x),
        },
    }
}

/// 展開の中間の木（本体と引数を展開した木）。[`expands`] の存在量化の引き金にだけ使う。
pub open spec fn witness(eb: Json, eas: Seq<Json>) -> bool {
    true
}

/// [`expands`] の、定義の呼び出しの場合。`eb` と `eas` は、本体と引数を展開した木である。
pub open spec fn expands_call(
    a: Json,
    defs: Seq<Json>,
    i: nat,
    args: Seq<Json>,
    ps: Seq<Seq<char>>,
    body: Json,
    eb: Json,
    eas: Seq<Json>,
    x: Json,
) -> bool
    decreases defs.len(), a, 0nat,
    via expands_call_dec
{
    &&& def_call(a, defs) == Some((i, args))
    &&& i < defs.len()
    &&& def_parts(defs[i as int]) == Some((ps, body))
    &&& eas.len() == args.len()
    &&& expands(body, eb, defs.take(i as int))
    &&& forall|j: int| 0 <= j < args.len() ==> expands(#[trigger] args[j], eas[j], defs)
    &&& closed(eb, ps)
    &&& hygienic(eb, ps, eas)
    &&& substituted(eb, ps, eas, x)
}

#[via_fn]
proof fn same_dec(a: Json, x: Json) {
    lemma_children_dec(a);
}

#[via_fn]
proof fn substituted_dec(t: Json, ps: Seq<Seq<char>>, eas: Seq<Json>, x: Json) {
    lemma_children_dec(t);
}

#[via_fn]
proof fn closed_dec(t: Json, scope: Seq<Seq<char>>) {
    lemma_children_dec(t);
    lemma_block_body_dec(t);
}

#[via_fn]
proof fn binds_dec(t: Json, w: Seq<char>) {
    lemma_children_dec(t);
}

#[via_fn]
proof fn mentions_dec(t: Json, w: Seq<char>) {
    lemma_children_dec(t);
}

#[via_fn]
proof fn expands_dec(a: Json, x: Json, defs: Seq<Json>) {
    lemma_children_dec(a);
}

#[via_fn]
proof fn expands_call_dec(
    a: Json,
    defs: Seq<Json>,
    i: nat,
    args: Seq<Json>,
    ps: Seq<Seq<char>>,
    body: Json,
    eb: Json,
    eas: Seq<Json>,
    x: Json,
) {
    lemma_args_dec(a, defs);
    if def_call(a, defs) == Some((i, args)) {
        assert forall|j: int| 0 <= j < args.len() implies decreases_to!(a => #[trigger] args[j]) by {
            assert(args[j] == (def_call(a, defs)->Some_0).1[j]);
        }
    }
}

/// 配列の要素と、オブジェクトの値は、その木より小さい。
pub proof fn lemma_children_dec(t: Json)
    ensures
        t matches Json::Arr(xs) ==> forall|i: int| 0 <= i < xs@.len() ==> decreases_to!(t => #[trigger] xs@[i]),
        t matches Json::Obj(ms) ==> forall|i: int| 0 <= i < ms@.len() ==> decreases_to!(t => (#[trigger] ms@[i]).value),
{
    lemma_arr_dec(t);
    if let Json::Obj(ms) = t {
        assert forall|i: int| 0 <= i < ms@.len() implies decreases_to!(t => (#[trigger] ms@[i]).value) by {
            vstd::std_specs::vec::axiom_vec_index_decreases(ms, i);
        }
    }
}

/// ブロックの本体は、そのブロックより小さい。
pub proof fn lemma_block_body_dec(t: Json)
    ensures
        block_parts(t) matches Some((_, body)) ==> decreases_to!(t => body),
{
    lemma_one_dec(t);
    if let Some((_, b)) = one(t) {
        lemma_get_dec(b);
    }
}

/// 呼び出しの引数は、その呼び出しより小さい。
pub proof fn lemma_args_dec(a: Json, defs: Seq<Json>)
    ensures
        def_call(a, defs) matches Some((_, args)) ==> forall|j: int| 0 <= j < args.len() ==> decreases_to!(a => #[trigger] args[j]),
{
    lemma_one_dec(a);
    if let Some((_, c)) = one(a) {
        lemma_get_dec(c);
        if let Some(aj) = get(c, "arguments"@) {
            lemma_arr_dec(aj);
        }
    }
}

// ---- 検査 ----

/// 名前 `x` が列 `v` にあるか。
fn contains_exec(v: &Vec<Vec<char>>, x: &Vec<char>) -> (r: bool)
    ensures
        r == strs(v@).contains(x@),
{
    let mut i = 0;
    while i < v.len()
        invariant
            i <= v@.len(),
            forall|q: int| 0 <= q < i ==> strs(v@)[q] != x@,
        decreases v.len() - i,
    {
        if chars_eq(&v[i], x) {
            proof {
                assert(strs(v@)[i as int] == x@);
            }
            return true;
        }
        i += 1;
    }
    false
}

/// 名前の列 `v` に、名前を写して加える。
fn append_names(out: &mut Vec<Vec<char>>, v: &Vec<Vec<char>>)
    ensures
        strs(final(out)@) == strs(old(out)@) + strs(v@),
{
    let ghost start = strs(out@);
    let mut i = 0;
    while i < v.len()
        invariant
            i <= v@.len(),
            strs(out@) == start + strs(v@).subrange(0, i as int),
        decreases v.len() - i,
    {
        let ghost before = out@;
        out.push(copy_chars(&v[i]));
        proof {
            assert(strs(out@) =~= strs(before).push(v@[i as int]@));
            assert(strs(v@).subrange(0, i + 1) =~= strs(v@).subrange(0, i as int).push(v@[i as int]@));
            assert(strs(out@) =~= start + strs(v@).subrange(0, i + 1));
        }
        i += 1;
    }
    proof {
        assert(strs(v@).subrange(0, v@.len() as int) =~= strs(v@));
    }
}

/// `a + b` は、`a` の名前も `b` の名前も含む。
proof fn lemma_concat_contains(a: Seq<Seq<char>>, b: Seq<Seq<char>>)
    ensures
        forall|w: Seq<char>| #[trigger] (a + b).contains(w) <== a.contains(w) || b.contains(w),
{
    assert forall|w: Seq<char>| a.contains(w) || b.contains(w) implies #[trigger] (a + b).contains(w) by {
        if a.contains(w) {
            let q = choose|q: int| 0 <= q < a.len() && a[q] == w;
            assert((a + b)[q] == w);
        } else {
            let q = choose|q: int| 0 <= q < b.len() && b[q] == w;
            assert((a + b)[a.len() + q] == w);
        }
    }
}

/// 名前の文字列の配列（[`str_list`]）。配列でないか、文字列でない要素があれば `None`。
fn str_list_full(j: &Json) -> (r: Option<Vec<Vec<char>>>)
    ensures
        match r {
            Some(v) => str_list(*j) == Some(strs(v@)),
            None => str_list(*j) is None,
        },
{
    let xs = match arr_exec(j) {
        Some(xs) => xs,
        None => return None,
    };
    let mut out: Vec<Vec<char>> = Vec::new();
    let mut i = 0;
    while i < xs.len()
        invariant
            i <= xs@.len(),
            arr(*j) == Some(xs@),
            out@.len() == i,
            forall|q: int| 0 <= q < i ==> #[trigger] str_of(xs@[q]) == Some(out@[q]@),
        decreases xs.len() - i,
    {
        match str_exec(&xs[i]) {
            Some(x) => out.push(copy_chars(x)),
            None => return None,
        }
        i += 1;
    }
    proof {
        assert(strs(out@) =~= xs@.map_values(|x: Json| str_of(x)->Some_0));
    }
    Some(out)
}

/// ローカル変数の参照の名前（[`local_name`]）。
fn local_name_exec(t: &Json) -> (r: Option<&Vec<char>>)
    ensures
        match r {
            Some(w) => local_name(*t) == Some(w@),
            None => local_name(*t) is None,
        },
{
    proof {
        reveal_strlit("local");
    }
    match one_exec(t) {
        Some((k, v)) => if eqk(k, "local") {
            str_exec(v)
        } else {
            None
        },
        None => None,
    }
}

/// ブロックの引数の名前と本体（[`block_parts`]）。
fn block_parts_exec(t: &Json) -> (r: Option<(Vec<Vec<char>>, &Json)>)
    ensures
        match r {
            Some((ps, body)) => block_parts(*t) == Some((strs(ps@), *body)),
            None => block_parts(*t) is None,
        },
{
    proof {
        reveal_strlit("block");
        reveal_strlit("parameters");
        reveal_strlit("body");
    }
    let (k, b) = match one_exec(t) {
        Some(x) => x,
        None => return None,
    };
    if !eqk(k, "block") {
        return None;
    }
    match (get_exec(b, "parameters"), get_exec(b, "body")) {
        (Some(p), Some(body)) => match str_list_full(p) {
            Some(ps) => Some((ps, body)),
            None => None,
        },
        _ => None,
    }
}

/// 木を写す（[`same`]）。
pub(crate) fn copy_exec(a: &Json) -> (r: Json)
    ensures
        same(*a, r),
    decreases a,
{
    proof {
        lemma_children_dec(*a);
    }
    match a {
        Json::Null => Json::Null,
        Json::Bool(b) => Json::Bool(*b),
        Json::Int(n) => Json::Int(*n),
        Json::Str(s) => Json::Str(copy_chars(s)),
        Json::Other => Json::Other,
        Json::Arr(xs) => {
            let mut ys: Vec<Json> = Vec::new();
            let mut i = 0;
            while i < xs.len()
                invariant
                    i <= xs@.len(),
                    ys@.len() == i,
                    *a == Json::Arr(*xs),
                    forall|q: int| 0 <= q < xs@.len() ==> decreases_to!(*a => #[trigger] xs@[q]),
                    forall|q: int| 0 <= q < i ==> same(#[trigger] xs@[q], ys@[q]),
                decreases xs.len() - i,
            {
                let y = copy_exec(&xs[i]);
                ys.push(y);
                i += 1;
            }
            Json::Arr(ys)
        },
        Json::Obj(ms) => {
            let mut ns: Vec<Member> = Vec::new();
            let mut i = 0;
            while i < ms.len()
                invariant
                    i <= ms@.len(),
                    ns@.len() == i,
                    *a == Json::Obj(*ms),
                    forall|q: int| 0 <= q < ms@.len() ==> decreases_to!(*a => (#[trigger] ms@[q]).value),
                    forall|q: int|
                        0 <= q < i ==> (#[trigger] ms@[q]).key@ == ns@[q].key@ && same(ms@[q].value, ns@[q].value),
                decreases ms.len() - i,
            {
                let v = copy_exec(&ms[i].value);
                ns.push(Member { key: copy_chars(&ms[i].key), value: v });
                i += 1;
            }
            Json::Obj(ns)
        },
    }
}

proof fn lemma_index_of_bound(s: Seq<Seq<char>>, x: Seq<char>)
    ensures
        index_of(s, x) matches Some(i) ==> 0 <= i < s.len(),
    decreases s.len(),
{
    if s.len() > 0 && s[0] != x {
        lemma_index_of_bound(s.drop_first(), x);
    }
}

/// 引数の名前 `ps` の参照に、木 `eas` を代入する（[`substituted`]）。
fn subst_exec(t: &Json, ps: &Vec<Vec<char>>, eas: &Vec<Json>) -> (r: Json)
    requires
        ps@.len() == eas@.len(),
    ensures
        substituted(*t, strs(ps@), eas@, r),
    decreases t,
{
    proof {
        lemma_children_dec(*t);
    }
    if let Some(w) = local_name_exec(t) {
        if let Some(j) = index_of_exec(ps, w) {
            proof {
                lemma_index_of_bound(strs(ps@), w@);
            }
            return copy_exec(&eas[j]);
        }
    }
    match t {
        Json::Arr(xs) => {
            let mut ys: Vec<Json> = Vec::new();
            let mut i = 0;
            while i < xs.len()
                invariant
                    i <= xs@.len(),
                    ys@.len() == i,
                    ps@.len() == eas@.len(),
                    *t == Json::Arr(*xs),
                    forall|q: int| 0 <= q < xs@.len() ==> decreases_to!(*t => #[trigger] xs@[q]),
                    forall|q: int| 0 <= q < i ==> substituted(#[trigger] xs@[q], strs(ps@), eas@, ys@[q]),
                decreases xs.len() - i,
            {
                let y = subst_exec(&xs[i], ps, eas);
                ys.push(y);
                i += 1;
            }
            Json::Arr(ys)
        },
        Json::Obj(ms) => {
            let mut ns: Vec<Member> = Vec::new();
            let mut i = 0;
            while i < ms.len()
                invariant
                    i <= ms@.len(),
                    ns@.len() == i,
                    ps@.len() == eas@.len(),
                    *t == Json::Obj(*ms),
                    forall|q: int| 0 <= q < ms@.len() ==> decreases_to!(*t => (#[trigger] ms@[q]).value),
                    forall|q: int|
                        0 <= q < i ==> (#[trigger] ms@[q]).key@ == ns@[q].key@ && substituted(
                            ms@[q].value,
                            strs(ps@),
                            eas@,
                            ns@[q].value,
                        ),
                decreases ms.len() - i,
            {
                let v = subst_exec(&ms[i].value, ps, eas);
                ns.push(Member { key: copy_chars(&ms[i].key), value: v });
                i += 1;
            }
            Json::Obj(ns)
        },
        _ => copy_exec(t),
    }
}

/// 木 `t` が、名前の列 `scope` のもとで閉じているか（[`closed`]）。
fn closed_exec(t: &Json, scope: &Vec<Vec<char>>) -> (r: bool)
    ensures
        r ==> closed(*t, strs(scope@)),
    decreases t,
{
    proof {
        lemma_children_dec(*t);
        lemma_block_body_dec(*t);
        reveal_strlit("local");
        reveal_strlit("constant");
        reveal_strlit("block");
        reveal_strlit("Set");
    }
    if let Some((k, v)) = one_exec(t) {
        if eqk(k, "local") {
            return match str_exec(v) {
                Some(w) => contains_exec(scope, w),
                None => false,
            };
        }
        if eqk(k, "constant") {
            return match str_exec(v) {
                Some(w) => eqk(w, "Set"),
                None => false,
            };
        }
        if eqk(k, "block") {
            return match block_parts_exec(t) {
                Some((ps, body)) => {
                    let mut inner: Vec<Vec<char>> = Vec::new();
                    append_names(&mut inner, scope);
                    append_names(&mut inner, &ps);
                    proof {
                        assert(strs(inner@) =~= strs(scope@) + strs(ps@));
                    }
                    closed_exec(body, &inner)
                },
                None => false,
            };
        }
    }
    match t {
        Json::Arr(xs) => {
            let mut i = 0;
            while i < xs.len()
                invariant
                    i <= xs@.len(),
                    *t == Json::Arr(*xs),
                    forall|q: int| 0 <= q < xs@.len() ==> decreases_to!(*t => #[trigger] xs@[q]),
                    forall|q: int| 0 <= q < i ==> closed(#[trigger] xs@[q], strs(scope@)),
                decreases xs.len() - i,
            {
                if !closed_exec(&xs[i], scope) {
                    return false;
                }
                i += 1;
            }
            true
        },
        Json::Obj(ms) => {
            let mut i = 0;
            while i < ms.len()
                invariant
                    i <= ms@.len(),
                    *t == Json::Obj(*ms),
                    forall|q: int| 0 <= q < ms@.len() ==> decreases_to!(*t => (#[trigger] ms@[q]).value),
                    forall|q: int| 0 <= q < i ==> closed((#[trigger] ms@[q]).value, strs(scope@)),
                decreases ms.len() - i,
            {
                if !closed_exec(&ms[i].value, scope) {
                    return false;
                }
                i += 1;
            }
            true
        },
        _ => true,
    }
}

/// 木 `t` のブロックの引数の名前を、`out` に加える（[`binds`]）。
fn collect_binders(t: &Json, out: &mut Vec<Vec<char>>)
    ensures
        forall|w: Seq<char>| strs(old(out)@).contains(w) ==> #[trigger] strs(final(out)@).contains(w),
        forall|w: Seq<char>| binds(*t, w) ==> #[trigger] strs(final(out)@).contains(w),
    decreases t,
{
    proof {
        lemma_children_dec(*t);
    }
    let ghost start = strs(out@);
    if let Some((ps, _)) = block_parts_exec(t) {
        append_names(out, &ps);
        proof {
            lemma_concat_contains(start, strs(ps@));
        }
    }
    let ghost mid = strs(out@);
    proof {
        assert(forall|w: Seq<char>| start.contains(w) ==> mid.contains(w));
        assert(forall|w: Seq<char>| (block_parts(*t) matches Some((ps, _)) && ps.contains(w)) ==> mid.contains(w));
    }
    match t {
        Json::Arr(xs) => {
            let mut i = 0;
            while i < xs.len()
                invariant
                    i <= xs@.len(),
                    *t == Json::Arr(*xs),
                    forall|q: int| 0 <= q < xs@.len() ==> decreases_to!(*t => #[trigger] xs@[q]),
                    forall|w: Seq<char>| mid.contains(w) ==> #[trigger] strs(out@).contains(w),
                    forall|q: int, w: Seq<char>| 0 <= q < i && #[trigger] binds(xs@[q], w) ==> strs(out@).contains(w),
                decreases xs.len() - i,
            {
                collect_binders(&xs[i], out);
                i += 1;
            }
            proof {
                assert forall|w: Seq<char>| binds(*t, w) implies #[trigger] strs(out@).contains(w) by {
                    if !mid.contains(w) {
                        let q = choose|q: int| 0 <= q < xs@.len() && binds(#[trigger] xs@[q], w);
                    }
                }
            }
        },
        Json::Obj(ms) => {
            let mut i = 0;
            while i < ms.len()
                invariant
                    i <= ms@.len(),
                    *t == Json::Obj(*ms),
                    forall|q: int| 0 <= q < ms@.len() ==> decreases_to!(*t => (#[trigger] ms@[q]).value),
                    forall|w: Seq<char>| mid.contains(w) ==> #[trigger] strs(out@).contains(w),
                    forall|q: int, w: Seq<char>|
                        0 <= q < i && #[trigger] binds(ms@[q].value, w) ==> strs(out@).contains(w),
                decreases ms.len() - i,
            {
                collect_binders(&ms[i].value, out);
                i += 1;
            }
            proof {
                assert forall|w: Seq<char>| binds(*t, w) implies #[trigger] strs(out@).contains(w) by {
                    if !mid.contains(w) {
                        let q = choose|q: int| 0 <= q < ms@.len() && binds((#[trigger] ms@[q]).value, w);
                    }
                }
            }
        },
        _ => {},
    }
}

/// 木 `t` に現れるローカル変数の名前を、`out` に加える（[`mentions`]）。
fn collect_mentions(t: &Json, out: &mut Vec<Vec<char>>)
    ensures
        forall|w: Seq<char>| strs(old(out)@).contains(w) ==> #[trigger] strs(final(out)@).contains(w),
        forall|w: Seq<char>| mentions(*t, w) ==> #[trigger] strs(final(out)@).contains(w),
    decreases t,
{
    proof {
        lemma_children_dec(*t);
    }
    let ghost start = strs(out@);
    if let Some(w) = local_name_exec(t) {
        let ghost before = out@;
        out.push(copy_chars(w));
        proof {
            assert(strs(out@) =~= strs(before).push(w@));
            assert(strs(out@)[strs(before).len() as int] == w@);
            assert forall|x: Seq<char>| start.contains(x) implies #[trigger] strs(out@).contains(x) by {
                let q = choose|q: int| 0 <= q < start.len() && start[q] == x;
                assert(strs(out@)[q] == x);
            }
        }
    }
    let ghost mid = strs(out@);
    proof {
        assert(forall|w: Seq<char>| start.contains(w) ==> mid.contains(w));
        assert(forall|w: Seq<char>| local_name(*t) == Some(w) ==> mid.contains(w));
    }
    match t {
        Json::Arr(xs) => {
            let mut i = 0;
            while i < xs.len()
                invariant
                    i <= xs@.len(),
                    *t == Json::Arr(*xs),
                    forall|q: int| 0 <= q < xs@.len() ==> decreases_to!(*t => #[trigger] xs@[q]),
                    forall|w: Seq<char>| mid.contains(w) ==> #[trigger] strs(out@).contains(w),
                    forall|q: int, w: Seq<char>| 0 <= q < i && #[trigger] mentions(xs@[q], w) ==> strs(out@).contains(w),
                decreases xs.len() - i,
            {
                collect_mentions(&xs[i], out);
                i += 1;
            }
            proof {
                assert forall|w: Seq<char>| mentions(*t, w) implies #[trigger] strs(out@).contains(w) by {
                    if !mid.contains(w) {
                        let q = choose|q: int| 0 <= q < xs@.len() && mentions(#[trigger] xs@[q], w);
                    }
                }
            }
        },
        Json::Obj(ms) => {
            let mut i = 0;
            while i < ms.len()
                invariant
                    i <= ms@.len(),
                    *t == Json::Obj(*ms),
                    forall|q: int| 0 <= q < ms@.len() ==> decreases_to!(*t => (#[trigger] ms@[q]).value),
                    forall|w: Seq<char>| mid.contains(w) ==> #[trigger] strs(out@).contains(w),
                    forall|q: int, w: Seq<char>|
                        0 <= q < i && #[trigger] mentions(ms@[q].value, w) ==> strs(out@).contains(w),
                decreases ms.len() - i,
            {
                collect_mentions(&ms[i].value, out);
                i += 1;
            }
            proof {
                assert forall|w: Seq<char>| mentions(*t, w) implies #[trigger] strs(out@).contains(w) by {
                    if !mid.contains(w) {
                        let q = choose|q: int| 0 <= q < ms@.len() && mentions((#[trigger] ms@[q]).value, w);
                    }
                }
            }
        },
        _ => {},
    }
}

/// 受け手もブロックも持たない呼び出しの、名前と引数の配列（[`call_parts`]）。
fn call_parts_exec(a: &Json) -> (r: Option<(&Vec<char>, &Json)>)
    ensures
        match r {
            Some((f, aj)) => call_parts(*a) == Some((f@, *aj)),
            None => call_parts(*a) is None,
        },
{
    proof {
        reveal_strlit("call");
        reveal_strlit("receiver");
        reveal_strlit("block");
        reveal_strlit("safe_navigation");
        reveal_strlit("name");
        reveal_strlit("arguments");
    }
    let (k, c) = match one_exec(a) {
        Some(x) => x,
        None => return None,
    };
    if !eqk(k, "call") {
        return None;
    }
    if !matches!(get_exec(c, "receiver"), Some(Json::Null)) || !matches!(get_exec(c, "block"), Some(Json::Null)) {
        return None;
    }
    if !matches!(get_exec(c, "safe_navigation"), Some(Json::Bool(false))) {
        return None;
    }
    match (get_exec(c, "name"), get_exec(c, "arguments")) {
        (Some(n), Some(aj)) => match str_exec(n) {
            Some(f) => if arr_exec(aj).is_some() {
                Some((f, aj))
            } else {
                None
            },
            None => None,
        },
        _ => None,
    }
}

/// 最初の `n` 個の定義の名前の列（[`def_names`]）。
fn def_names_exec(defs: &Vec<Json>, n: usize) -> (r: Vec<Vec<char>>)
    requires
        n <= defs@.len(),
    ensures
        strs(r@) == def_names(defs@.take(n as int)),
{
    let mut out: Vec<Vec<char>> = Vec::new();
    let mut k = 0;
    while k < n
        invariant
            k <= n,
            n <= defs@.len(),
            out@.len() == k,
            forall|q: int| 0 <= q < k ==> (#[trigger] out@[q])@ == name_of(defs@[q]),
        decreases n - k,
    {
        out.push(name_of_exec(&defs[k]));
        k += 1;
    }
    proof {
        assert(strs(out@) =~= def_names(defs@.take(n as int)));
    }
    out
}

/// 最初の `n` 個の定義のどれかの呼び出しなら、その定義の位置と引数（[`def_call`]）。
fn def_call_exec<'a>(a: &'a Json, defs: &Vec<Json>, n: usize) -> (r: Option<(usize, &'a Vec<Json>)>)
    requires
        n <= defs@.len(),
    ensures
        match r {
            Some((i, args)) => def_call(*a, defs@.take(n as int)) == Some((i as nat, args@)) && i < n,
            None => def_call(*a, defs@.take(n as int)) is None,
        },
{
    let (f, aj) = match call_parts_exec(a) {
        Some(x) => x,
        None => return None,
    };
    let names = def_names_exec(defs, n);
    match index_of_exec(&names, f) {
        Some(i) => {
            proof {
                lemma_index_of_bound(strs(names@), f@);
            }
            match arr_exec(aj) {
                Some(args) => Some((i, args)),
                None => None,
            }
        },
        None => None,
    }
}

/// 定義の引数の名前と本体（[`def_parts`]）。
fn def_parts_exec(d: &Json) -> (r: Option<(Vec<Vec<char>>, &Json)>)
    ensures
        r matches Some((ps, body)) ==> def_parts(*d) == Some((strs(ps@), *body)),
{
    proof {
        reveal_strlit("parameters");
        reveal_strlit("body");
    }
    match (get_exec(d, "parameters"), get_exec(d, "body")) {
        (Some(p), Some(body)) => match str_list_full(p) {
            Some(ps) => Some((ps, body)),
            None => None,
        },
        _ => None,
    }
}

/// 本体 `eb` に `eas` を代入しても名前が捕まらないか（[`hygienic`]）。
fn hygienic_exec(eb: &Json, ps: &Vec<Vec<char>>, eas: &Vec<Json>) -> (r: bool)
    ensures
        r ==> hygienic(*eb, strs(ps@), eas@),
{
    let mut binders: Vec<Vec<char>> = Vec::new();
    collect_binders(eb, &mut binders);
    let mut names: Vec<Vec<char>> = Vec::new();
    let mut j = 0;
    while j < eas.len()
        invariant
            j <= eas@.len(),
            forall|q: int, w: Seq<char>| 0 <= q < j && #[trigger] mentions(eas@[q], w) ==> strs(names@).contains(w),
        decreases eas.len() - j,
    {
        collect_mentions(&eas[j], &mut names);
        j += 1;
    }
    let mut k = 0;
    while k < binders.len()
        invariant
            k <= binders@.len(),
            forall|q: int|
                0 <= q < k ==> !strs(ps@).contains(#[trigger] strs(binders@)[q]) && !strs(names@).contains(
                    strs(binders@)[q],
                ),
        decreases binders.len() - k,
    {
        if contains_exec(ps, &binders[k]) || contains_exec(&names, &binders[k]) {
            return false;
        }
        proof {
            assert(strs(binders@)[k as int] == binders@[k as int]@);
        }
        k += 1;
    }
    proof {
        assert forall|w: Seq<char>| #[trigger] binds(*eb, w) implies !strs(ps@).contains(w) && forall|q: int|
            0 <= q < eas@.len() ==> !mentions(#[trigger] eas@[q], w) by {
            assert(strs(binders@).contains(w));
            let q = choose|q: int| 0 <= q < strs(binders@).len() && strs(binders@)[q] == w;
            assert(!strs(names@).contains(strs(binders@)[q]));
        }
    }
    true
}

/// 木 `a` の、最初の `n` 個の定義の呼び出しを展開する（[`expands`]）。展開できなければ `None`。
pub(crate) fn expand_exec(a: &Json, defs: &Vec<Json>, n: usize) -> (r: Option<Json>)
    requires
        n <= defs@.len(),
    ensures
        r matches Some(x) ==> expands(*a, x, defs@.take(n as int)),
    decreases n, a,
{
    let ghost dn = defs@.take(n as int);
    proof {
        lemma_children_dec(*a);
        lemma_args_dec(*a, dn);
    }
    if let Some((i, args)) = def_call_exec(a, defs, n) {
        let (ps, body) = match def_parts_exec(&defs[i]) {
            Some(x) => x,
            None => return None,
        };
        if args.len() != ps.len() {
            return None;
        }
        let eb = match expand_exec(body, defs, i) {
            Some(x) => x,
            None => return None,
        };
        proof {
            assert forall|q: int| 0 <= q < args@.len() implies decreases_to!(*a => #[trigger] args@[q]) by {
                assert(args@[q] == (def_call(*a, dn)->Some_0).1[q]);
            }
        }
        let mut eas: Vec<Json> = Vec::new();
        let mut j = 0;
        while j < args.len()
            invariant
                j <= args@.len(),
                eas@.len() == j,
                n <= defs@.len(),
                dn == defs@.take(n as int),
                def_call(*a, dn) == Some((i as nat, args@)),
                forall|q: int| 0 <= q < args@.len() ==> decreases_to!(*a => #[trigger] args@[q]),
                forall|q: int| 0 <= q < j ==> expands(#[trigger] args@[q], eas@[q], dn),
            decreases args.len() - j,
        {
            match expand_exec(&args[j], defs, n) {
                Some(x) => eas.push(x),
                None => return None,
            }
            j += 1;
        }
        if !closed_exec(&eb, &ps) || !hygienic_exec(&eb, &ps, &eas) {
            return None;
        }
        let x = subst_exec(&eb, &ps, &eas);
        proof {
            assert(dn[i as int] == defs@[i as int]);
            assert(dn.take(i as int) =~= defs@.take(i as int));
            assert(expands_call(*a, dn, i as nat, args@, strs(ps@), *body, eb, eas@, x));
            assert(def_parts(dn[i as int]) == Some((strs(ps@), *body)));
            assert(witness(eb, eas@));
            assert(expands(*a, x, dn));
        }
        return Some(x);
    }
    match a {
        Json::Arr(xs) => {
            let mut ys: Vec<Json> = Vec::new();
            let mut i = 0;
            while i < xs.len()
                invariant
                    i <= xs@.len(),
                    ys@.len() == i,
                    n <= defs@.len(),
                    dn == defs@.take(n as int),
                    *a == Json::Arr(*xs),
                    forall|q: int| 0 <= q < xs@.len() ==> decreases_to!(*a => #[trigger] xs@[q]),
                    forall|q: int| 0 <= q < i ==> expands(#[trigger] xs@[q], ys@[q], dn),
                decreases xs.len() - i,
            {
                match expand_exec(&xs[i], defs, n) {
                    Some(y) => ys.push(y),
                    None => return None,
                }
                i += 1;
            }
            Some(Json::Arr(ys))
        },
        Json::Obj(ms) => {
            let mut ns: Vec<Member> = Vec::new();
            let mut i = 0;
            while i < ms.len()
                invariant
                    i <= ms@.len(),
                    ns@.len() == i,
                    n <= defs@.len(),
                    dn == defs@.take(n as int),
                    *a == Json::Obj(*ms),
                    forall|q: int| 0 <= q < ms@.len() ==> decreases_to!(*a => (#[trigger] ms@[q]).value),
                    forall|q: int|
                        0 <= q < i ==> (#[trigger] ms@[q]).key@ == ns@[q].key@ && expands(ms@[q].value, ns@[q].value, dn),
                decreases ms.len() - i,
            {
                match expand_exec(&ms[i].value, defs, n) {
                    Some(v) => ns.push(Member { key: copy_chars(&ms[i].key), value: v }),
                    None => return None,
                }
                i += 1;
            }
            Some(Json::Obj(ns))
        },
        _ => Some(copy_exec(a)),
    }
}

/// 木 `a` の、定義 `defs` の呼び出しをすべて展開する（[`expands`]）。展開できなければ `None`。
pub fn expand_all(a: &Json, defs: &Vec<Json>) -> (r: Option<Json>)
    ensures
        r matches Some(x) ==> expands(*a, x, defs@),
{
    let r = expand_exec(a, defs, defs.len());
    proof {
        assert(defs@.take(defs@.len() as int) =~= defs@);
    }
    r
}

} // verus!
