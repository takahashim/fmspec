//! `define` の定義の展開（仕様と検査）。
//!
//! 宣言の記録は、Prismの構文木を機械的に写した射影である（[`crate::ir::ast`]）。式ブロックの中の、受け手もブロックも
//! 持たない `名前(引数, ...)` の呼び出しで、名前が `define` の定義の名前であるものは、定義の本体の式に引数を
//! 代入した式を表す。ここでは、その展開を、展開の前の木と後の木の関係 [`expands`] として定める。
//!
//! - 定義は `{"name": 名前, "parameters": [引数の名前, ...], "body": 式, "values": [{"name", "value"}, ...]}` で、
//!   記録の `"definitions"` に並ぶ。`"values"` は、本体が読んだ構築時の値（定義の位置のローカル変数と Ruby の定数）
//! - 定義の本体は、それより前の定義だけを呼べる。本体を、それより前の定義で展開してから引数を代入するので、展開は
//!   （定義の数, 木）の順で減り、停止する
//! - 本体は閉じている（[`closed`]）。参照できるのは、定義の引数、本体の中のブロックの引数、定義の構築時の値の名前
//!   だけである。Rubyの定数は、`Set[...]` の受け手の `Set` か、構築時の値の名前だけを書ける
//! - 代入で名前が捕まらない（[`hygienic`]）。本体の中のブロックの引数は、定義の引数とも、構築時の値の名前とも、
//!   代入する引数の木に現れるどの名前とも重ならない
//! - 引数の代入と同時に、本体の構築時の値の参照を、定義の記録の値 `{"built": 値}` に置き換える（[`instantiated`]）。
//!   値は定義の位置で読んだもので、呼び出しの位置の同じ名前の値とは別である。引数の木はそのまま写すので、引数の中の
//!   ローカル変数は、呼び出し側の構築時の値として照らす
//!
//! 展開した木は、展開の前の木と同じく、[`crate::ir::ast::ast_rel`] でIRと照らす。
//!
//! ブロックの本体の途中の代入 `{"write": {"name", "depth", "value"}}` は、定義の展開と let の代入の前に、
//! 後の文の名前の参照に右辺を代入する（[`localized`]）。代入の名前は互いにもブロックの引数とも重ならず、
//! 右辺は自分と後の名前を参照せず、代入で名前は捕まらない。
//!
//! 操作の記録の `"lets": [{"name", "block"}, ...]` は、`let` で名前を付けた式である。定義の展開の前に、記録の中の
//! let の名前の参照に、その式を代入する（[`let_expands`]）。let の式は前の let だけを参照でき、名前は互いにも外側の
//! 名前とも重ならず、代入で名前は捕まらない。

#[cfg(verus_keep_ghost)]
use crate::ir::ast::{name_of, names_in, str_list, values_of};
use crate::ir::ast_check::{name_of_exec, names_in_exec, values_exec};
#[cfg(verus_keep_ghost)]
use crate::ir::ir::{lemma_arr_dec, lemma_get_dec, lemma_one_dec};
#[cfg(verus_keep_ghost)]
use crate::ir::ir_json::{arr, get, index_of, one, opt_arr, str_of, strs};
use crate::ir::ir_json::{arr_exec, chars_eq, copy_chars, eqk, get_exec};
use crate::ir::ir_json::{index_of_exec, one_exec, present, str_exec, Json, Member};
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

/// Ruby の定数の参照 `{"constant": 名前}` なら、その名前。
pub open spec fn constant_name(t: Json) -> Option<Seq<char>> {
    match one(t) {
        Some((k, v)) => if k == "constant"@ {
            str_of(v)
        } else {
            None
        },
        None => None,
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

/// 構築時の値の記録 `v`（`{"name", "value"}`）の値を、`{"built": 値}` として写した木が `x` である。
/// `{"built": 値}` は展開だけが作る節点で、構文木の射影には現れない（[`crate::ir::ast::node_rel`]）。
pub open spec fn built_node(v: Json, x: Json) -> bool {
    get(v, "value"@) matches Some(val) && (one(x) matches Some((k, y)) && k == "built"@ && same(val, y))
}

/// `t` の中のローカル変数の参照のうち、名前が `ps[j]` のものを `eas[j]` に、そうでなく `vn[j]` のものを
/// 構築時の値 `vals[j]` の `{"built": 値}`（[`built_node`]）に置き換えた木が `x` である。`Set` 以外の Ruby の定数の
/// 参照も、構築時の値として同じように置き換え、名前が `vn` になければ対応しない。
///
/// 定義の呼び出しの展開で、本体の引数を代入し、本体が読んだ構築時の値をリテラルにする。代入する引数の木は
/// そのまま写すので、引数の木の中のローカル変数（呼び出し側の構築時の値）は置き換えない。
pub open spec fn instantiated(
    t: Json,
    ps: Seq<Seq<char>>,
    eas: Seq<Json>,
    vn: Seq<Seq<char>>,
    vals: Seq<Json>,
    x: Json,
) -> bool
    decreases t,
    via instantiated_dec
{
    match local_name(t) {
        Some(w) if index_of(ps, w) is Some => {
            let j = index_of(ps, w)->Some_0;
            0 <= j < eas.len() && same(eas[j], x)
        },
        Some(w) if index_of(vn, w) is Some => {
            let j = index_of(vn, w)->Some_0;
            0 <= j < vals.len() && built_node(vals[j], x)
        },
        _ => match constant_name(t) {
            Some(w) if w != "Set"@ => match index_of(vn, w) {
                Some(j) => 0 <= j < vals.len() && built_node(vals[j], x),
                None => false,
            },
            _ => match (t, x) {
            (Json::Arr(xs), Json::Arr(ys)) => xs@.len() == ys@.len() && forall|i: int|
                0 <= i < xs@.len() ==> instantiated(#[trigger] xs@[i], ps, eas, vn, vals, ys@[i]),
            (Json::Obj(ms), Json::Obj(ns)) => ms@.len() == ns@.len() && forall|i: int|
                0 <= i < ms@.len() ==> (#[trigger] ms@[i]).key@ == ns@[i].key@ && instantiated(
                    ms@[i].value,
                    ps,
                    eas,
                    vn,
                    vals,
                    ns@[i].value,
                ),
            _ => same(t, x),
        },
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
/// Rubyの定数の参照は `Set` か、`scope` の名前である。
pub open spec fn closed(t: Json, scope: Seq<Seq<char>>) -> bool
    decreases t,
    via closed_dec
{
    match one(t) {
        Some((k, v)) if k == "local"@ => str_of(v) matches Some(w) && scope.contains(w),
        Some((k, v)) if k == "constant"@ => str_of(v) matches Some(w) && (w == "Set"@ || scope.contains(w)),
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
/// 各引数を展開した木 `eas` を代入し、構築時の値の参照を定義の記録の値に置き換えた木を表す（[`instantiated`]）。
/// `eb` は、引数と構築時の値の名前のもとで閉じていて（[`closed`]）、代入で名前が捕まらない（[`hygienic`]）。
/// 呼び出しでない節点は、同じ形のまま子を展開する。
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
    &&& closed(eb, ps + names_in(defs[i as int], "values"@))
    &&& hygienic(eb, ps + names_in(defs[i as int], "values"@), eas)
    &&& instantiated(eb, ps, eas, names_in(defs[i as int], "values"@), values_of(defs[i as int]), x)
}

/// let の記録 `{"name": 名前, "block": {"block": {"parameters": [], "body": [式]}}}` の名前と式。
pub open spec fn let_parts(l: Json) -> Option<(Seq<char>, Json)> {
    match (get(l, "name"@), get(l, "block"@)) {
        (Some(nj), Some(b)) => match (str_of(nj), block_parts(b)) {
            (Some(n), Some((ps, body))) => match arr(body) {
                Some(xs) => if ps.len() == 0 && xs.len() == 1 {
                    Some((n, xs[0]))
                } else {
                    None
                },
                None => None,
            },
            _ => None,
        },
        _ => None,
    }
}

/// 記録の `"scope"` の名前の列 `k`。なければ空。
pub open spec fn scope_names(d: Json, k: Seq<char>) -> Seq<Seq<char>> {
    match get(d, "scope"@) {
        Some(sc) => match get(sc, k) {
            Some(j) => match str_list(j) {
                Some(ns) => ns,
                None => Seq::empty(),
            },
            None => Seq::empty(),
        },
        None => Seq::empty(),
    }
}

/// 記録の `"process"` のブロックの引数の名前。なければ空。
pub open spec fn process_param(d: Json) -> Seq<Seq<char>> {
    match get(d, "process"@) {
        Some(pj) => match get(pj, "parameter"@) {
            Some(q) => match str_of(q) {
                Some(w) => seq![w],
                None => Seq::empty(),
            },
            None => Seq::empty(),
        },
        None => Seq::empty(),
    }
}

/// 操作のブロックの外側から見える名前。操作のブロックの引数、内部選択を代入した局所変数、構築時の値、
/// プロセスのブロックの引数。let の名前は、これらと重ならない。
pub open spec fn outer_names(d: Json) -> Seq<Seq<char>> {
    scope_names(d, "parameters"@) + scope_names(d, "choices"@) + names_in(d, "values"@) + process_param(d)
}

/// let の記録 `l` は、名前 `n` の式で、その式の中の前の let の参照（名前 `ps`）に、それらの式 `eas` を
/// 代入した木が `eb` である。代入で名前は捕まらない。
pub open spec fn let_expanded(l: Json, n: Seq<char>, ps: Seq<Seq<char>>, eas: Seq<Json>, eb: Json) -> bool {
    match let_parts(l) {
        Some((m, body)) => m == n && substituted(body, ps, eas, eb) && hygienic(body, ps, eas),
        None => false,
    }
}

/// let の記録の列 `ls` の名前が `ns` で、前の let を代入した式が `ebs` である。名前は互いに重ならず、
/// 外側の名前 `outer` とも重ならない。
pub open spec fn lets_expanded(ls: Seq<Json>, ns: Seq<Seq<char>>, ebs: Seq<Json>, outer: Seq<Seq<char>>) -> bool {
    &&& ns.len() == ls.len()
    &&& ebs.len() == ls.len()
    &&& forall|i: int|
        0 <= i < ls.len() ==> #[trigger] let_expanded(ls[i], ns[i], ns.take(i), ebs.take(i), ebs[i])
    &&& forall|i: int, j: int| 0 <= i < j < ns.len() ==> #[trigger] ns[i] != #[trigger] ns[j]
    &&& forall|i: int| 0 <= i < ns.len() ==> !outer.contains(#[trigger] ns[i])
}

/// 記録の要素 `z` は、要素 `m` の値の let の参照に式を代入したものである。`"lets"` そのものは写すだけである。
pub open spec fn member_let(m: Member, z: Member, ns: Seq<Seq<char>>, ebs: Seq<Json>) -> bool {
    &&& m.key@ == z.key@
    &&& if m.key@ == "lets"@ {
        same(m.value, z.value)
    } else {
        substituted(m.value, ns, ebs, z.value) && hygienic(m.value, ns, ebs)
    }
}

/// let の名前と式（[`let_expands`] の存在量化の引き金にだけ使う）。
pub open spec fn let_witness(ns: Seq<Seq<char>>, ebs: Seq<Json>) -> bool {
    true
}

/// `y` は、記録 `d` の `"lets"` の名前の参照に、その式を代入した記録である。
///
/// let の式は、前の let だけを参照できる（前の let を代入してから、記録に代入する）。記録の中のブロックの引数は、
/// let の名前とも、let の式に現れるどの名前とも重ならない。`"lets"` がなければ、`y` は `d` と同じである。
pub open spec fn let_expands(d: Json, y: Json) -> bool {
    match (opt_arr(d, "lets"@), d, y) {
        (Some(ls), Json::Obj(ms), Json::Obj(zs)) => exists|ns: Seq<Seq<char>>, ebs: Seq<Json>|
            #[trigger] let_witness(ns, ebs) && lets_expanded(ls, ns, ebs, outer_names(d)) && ms@.len() == zs@.len()
                && forall|i: int| 0 <= i < ms@.len() ==> member_let(#[trigger] ms@[i], zs@[i], ns, ebs),
        _ => false,
    }
}

// ---- 本体の途中の代入 ----

/// 本体の代入の文 `{"write": {"name": 名前, "depth": 0, "value": 式}}` の名前と右辺。`depth` は Prism の、
/// 代入先の変数を宣言したスコープまでの深さで、0 なら、代入を書いたブロックの変数である。
pub open spec fn write_parts(s: Json) -> Option<(Seq<char>, Json)> {
    match one(s) {
        Some((k, w)) => if k == "write"@ && get(w, "depth"@) == Some(Json::Int(0)) {
            match (get(w, "name"@), get(w, "value"@)) {
                (Some(nj), Some(v)) => match str_of(nj) {
                    Some(n) => Some((n, v)),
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

/// 本体の文が2つ以上のブロックの、引数の名前、最後の文より前の文の列、最後の文。
pub open spec fn local_block(t: Json) -> Option<(Seq<Seq<char>>, Seq<Json>, Json)> {
    match block_parts(t) {
        Some((ps, body)) => match arr(body) {
            Some(xs) => if xs.len() >= 2 {
                Some((ps, xs.take(xs.len() - 1), xs[xs.len() - 1]))
            } else {
                None
            },
            None => None,
        },
        None => None,
    }
}

/// `i` 番目の代入の文 `w` は、名前 `ns[i]` に右辺を代入する。右辺の前の代入の名前の参照に、それらの式を代入した木が
/// `ebs[i]` で、代入で名前は捕まらない。右辺は、自分と後の代入の名前を参照しない（Ruby では、代入する前の変数は nil で、
/// まだ代入していない名前はメソッドの呼び出しである）。
pub open spec fn local_expanded(w: Json, ns: Seq<Seq<char>>, i: int, ebs: Seq<Json>) -> bool {
    local_substituted(w, ns, i, ebs) && local_fresh(w, ns, i)
}

/// `i` 番目の代入の文 `w` の名前が `ns[i]` で、右辺に前の代入を代入した木が `ebs[i]` である。
pub open spec fn local_substituted(w: Json, ns: Seq<Seq<char>>, i: int, ebs: Seq<Json>) -> bool {
    match write_parts(w) {
        Some((n, v)) => n == ns[i] && substituted(v, ns.take(i), ebs.take(i), ebs[i]) && hygienic(v, ns.take(i), ebs.take(i)),
        None => false,
    }
}

/// `i` 番目の代入の文 `w` の右辺は、`ns` の `i` 番目以降の名前を参照しない。
pub open spec fn local_fresh(w: Json, ns: Seq<Seq<char>>, i: int) -> bool {
    match write_parts(w) {
        Some((_n, v)) => forall|j: int| i <= j < ns.len() ==> !mentions(v, #[trigger] ns[j]),
        None => false,
    }
}

/// 代入の文の列 `ws` の名前が `ns` で、前の代入を代入した右辺が `ebs` である。名前は互いに重ならず、
/// ブロックの引数 `ps` とも重ならない。
pub open spec fn locals_expanded(ws: Seq<Json>, ns: Seq<Seq<char>>, ebs: Seq<Json>, ps: Seq<Seq<char>>) -> bool {
    &&& ns.len() == ws.len()
    &&& ebs.len() == ws.len()
    &&& forall|i: int| 0 <= i < ws.len() ==> #[trigger] local_expanded(ws[i], ns, i, ebs)
    &&& forall|i: int, j: int| 0 <= i < j < ns.len() ==> #[trigger] ns[i] != #[trigger] ns[j]
    &&& forall|i: int| 0 <= i < ns.len() ==> !ps.contains(#[trigger] ns[i])
}

/// ブロックの要素 `z` は、要素 `m` と同じで、`"body"` だけを、最後の式 `e` に代入の式を代入した木の1つの文にする。
pub open spec fn body_member(m: Member, z: Member, e: Json, ns: Seq<Seq<char>>, ebs: Seq<Json>) -> bool {
    &&& m.key@ == z.key@
    &&& if m.key@ == "body"@ {
        z.value matches Json::Arr(ys) && ys@.len() == 1 && substituted(e, ns, ebs, ys@[0])
    } else {
        same(m.value, z.value)
    }
}

/// `x` は、ブロック `t` の本体を、最後の式 `e` に代入の式を代入した木だけにしたブロックである。
pub open spec fn block_with_body(t: Json, x: Json, e: Json, ns: Seq<Seq<char>>, ebs: Seq<Json>) -> bool {
    match (t, x) {
        (Json::Obj(ms), Json::Obj(zs)) => ms@.len() == 1 && zs@.len() == 1 && ms@[0].key@ == zs@[0].key@ && match (
            ms@[0].value,
            zs@[0].value,
        ) {
            (Json::Obj(bs), Json::Obj(cs)) => bs@.len() == cs@.len() && forall|i: int|
                0 <= i < bs@.len() ==> body_member(#[trigger] bs@[i], cs@[i], e, ns, ebs),
            _ => false,
        },
        _ => false,
    }
}

/// `x` は、`t` の中の、本体の途中に代入の文 `名前 = 式` を持つブロックの、名前の参照に右辺を代入した木である。
///
/// 代入の文のあるブロックは、最後の式の代入の名前の参照に、右辺（前の代入を代入したもの）を代入した式だけを
/// 本体にしたブロックになる。代入の名前は、互いにもブロックの引数とも重ならず、右辺は自分と後の名前を参照せず、
/// 代入で名前は捕まらない。そうしたブロックの中は、たどらない（代入は、式ブロックの直下にだけ書く）。
/// ほかの節点は、同じ形のまま子をたどる。
pub open spec fn localized(t: Json, x: Json) -> bool
    decreases t,
    via localized_dec
{
    match local_block(t) {
        Some((ps, ws, e)) => exists|ns: Seq<Seq<char>>, ebs: Seq<Json>|
            #[trigger] let_witness(ns, ebs) && locals_expanded(ws, ns, ebs, ps) && hygienic(e, ns, ebs)
                && block_with_body(t, x, e, ns, ebs),
        None => match (t, x) {
            (Json::Arr(xs), Json::Arr(ys)) => xs@.len() == ys@.len() && forall|i: int|
                0 <= i < xs@.len() ==> localized(#[trigger] xs@[i], ys@[i]),
            (Json::Obj(ms), Json::Obj(ns)) => ms@.len() == ns@.len() && forall|i: int|
                0 <= i < ms@.len() ==> (#[trigger] ms@[i]).key@ == ns@[i].key@ && localized(ms@[i].value, ns@[i].value),
            _ => same(t, x),
        },
    }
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
proof fn instantiated_dec(
    t: Json,
    ps: Seq<Seq<char>>,
    eas: Seq<Json>,
    vn: Seq<Seq<char>>,
    vals: Seq<Json>,
    x: Json,
) {
    lemma_children_dec(t);
}

#[via_fn]
proof fn localized_dec(t: Json, x: Json) {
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

/// Ruby の定数の参照の名前（[`constant_name`]）。
fn constant_name_exec(t: &Json) -> (r: Option<&Vec<char>>)
    ensures
        match r {
            Some(w) => constant_name(*t) == Some(w@),
            None => constant_name(*t) is None,
        },
{
    proof {
        reveal_strlit("constant");
    }
    match one_exec(t) {
        Some((k, v)) => if eqk(k, "constant") {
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

/// 構築時の値の記録 `v` の値を、`{"built": 値}` に写す（[`built_node`]）。値がなければ `None`。
fn built_node_exec(v: &Json) -> (r: Option<Json>)
    ensures
        r matches Some(x) ==> built_node(*v, x),
{
    proof {
        reveal_strlit("value");
        reveal_strlit("built");
    }
    let val = match get_exec(v, "value") {
        Some(val) => val,
        None => return None,
    };
    let mut key: Vec<char> = Vec::new();
    key.push('b');
    key.push('u');
    key.push('i');
    key.push('l');
    key.push('t');
    let mut ms: Vec<Member> = Vec::new();
    ms.push(Member { key, value: copy_exec(val) });
    let x = Json::Obj(ms);
    proof {
        assert(ms@[0].key@ =~= "built"@);
    }
    Some(x)
}

/// 引数の名前 `ps` の参照に木 `eas` を代入し、構築時の値の名前 `vn` の参照を値 `vals` の `{"built": 値}` にする
/// （[`instantiated`]）。値の記録に値がなければ `None`。
fn inst_exec(t: &Json, ps: &Vec<Vec<char>>, eas: &Vec<Json>, vn: &Vec<Vec<char>>, vals: &Vec<Json>) -> (r: Option<Json>)
    requires
        ps@.len() == eas@.len(),
        vn@.len() == vals@.len(),
    ensures
        r matches Some(x) ==> instantiated(*t, strs(ps@), eas@, strs(vn@), vals@, x),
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
            return Some(copy_exec(&eas[j]));
        }
        if let Some(j) = index_of_exec(vn, w) {
            proof {
                lemma_index_of_bound(strs(vn@), w@);
            }
            return built_node_exec(&vals[j]);
        }
    }
    if let Some(w) = constant_name_exec(t) {
        proof {
            reveal_strlit("Set");
        }
        if !eqk(w, "Set") {
            return match index_of_exec(vn, w) {
                Some(j) => {
                    proof {
                        lemma_index_of_bound(strs(vn@), w@);
                    }
                    built_node_exec(&vals[j])
                },
                None => None,
            };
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
                    vn@.len() == vals@.len(),
                    *t == Json::Arr(*xs),
                    forall|q: int| 0 <= q < xs@.len() ==> decreases_to!(*t => #[trigger] xs@[q]),
                    forall|q: int|
                        0 <= q < i ==> instantiated(#[trigger] xs@[q], strs(ps@), eas@, strs(vn@), vals@, ys@[q]),
                decreases xs.len() - i,
            {
                match inst_exec(&xs[i], ps, eas, vn, vals) {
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
                    ps@.len() == eas@.len(),
                    vn@.len() == vals@.len(),
                    *t == Json::Obj(*ms),
                    forall|q: int| 0 <= q < ms@.len() ==> decreases_to!(*t => (#[trigger] ms@[q]).value),
                    forall|q: int|
                        0 <= q < i ==> (#[trigger] ms@[q]).key@ == ns@[q].key@ && instantiated(
                            ms@[q].value,
                            strs(ps@),
                            eas@,
                            strs(vn@),
                            vals@,
                            ns@[q].value,
                        ),
                decreases ms.len() - i,
            {
                match inst_exec(&ms[i].value, ps, eas, vn, vals) {
                    Some(v) => ns.push(Member { key: copy_chars(&ms[i].key), value: v }),
                    None => return None,
                }
                i += 1;
            }
            Some(Json::Obj(ns))
        },
        _ => Some(copy_exec(t)),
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
                Some(w) => eqk(w, "Set") || contains_exec(scope, w),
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
        // 本体が読んだ構築時の値。本体の中の参照は、引数を代入するときに、記録の値のリテラルにする。
        proof {
            reveal_strlit("values");
        }
        let vn = names_in_exec(&defs[i], "values");
        let empty: Vec<Json> = Vec::new();
        let vals = match values_exec(&defs[i], &empty) {
            Some(v) => v,
            None => return None,
        };
        if vn.len() != vals.len() {
            return None;
        }
        let mut scope: Vec<Vec<char>> = Vec::new();
        append_names(&mut scope, &ps);
        append_names(&mut scope, &vn);
        if !closed_exec(&eb, &scope) || !hygienic_exec(&eb, &scope, &eas) {
            return None;
        }
        let x = match inst_exec(&eb, &ps, &eas, &vn, vals) {
            Some(x) => x,
            None => return None,
        };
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

/// let の記録の名前と式（[`let_parts`]）。
fn let_parts_exec(l: &Json) -> (r: Option<(&Vec<char>, &Json)>)
    ensures
        r matches Some((n, e)) ==> let_parts(*l) == Some((n@, *e)),
{
    proof {
        reveal_strlit("name");
        reveal_strlit("block");
    }
    let (nj, b) = match (get_exec(l, "name"), get_exec(l, "block")) {
        (Some(nj), Some(b)) => (nj, b),
        _ => return None,
    };
    let (n, (ps, body)) = match (str_exec(nj), block_parts_exec(b)) {
        (Some(n), Some(x)) => (n, x),
        _ => return None,
    };
    match arr_exec(body) {
        Some(xs) => if ps.len() == 0 && xs.len() == 1 {
            Some((n, &xs[0]))
        } else {
            None
        },
        None => None,
    }
}

/// 記録の `"scope"` の名前の列 `k`（[`scope_names`]）を、`out` に加える。
fn scope_names_exec(d: &Json, k: &str, out: &mut Vec<Vec<char>>)
    requires
        k.is_ascii(),
    ensures
        strs(final(out)@) == strs(old(out)@) + scope_names(*d, k@),
{
    proof {
        reveal_strlit("scope");
    }
    if let Some(sc) = get_exec(d, "scope") {
        if let Some(j) = get_exec(sc, k) {
            if let Some(ns) = str_list_full(j) {
                append_names(out, &ns);
                return;
            }
        }
    }
    proof {
        assert(strs(out@) =~= strs(out@) + Seq::<Seq<char>>::empty());
    }
}

/// 外側から見える名前（[`outer_names`]）。
fn outer_names_exec(d: &Json) -> (r: Vec<Vec<char>>)
    ensures
        strs(r@) == outer_names(*d),
{
    proof {
        reveal_strlit("parameters");
        reveal_strlit("choices");
        reveal_strlit("values");
        reveal_strlit("process");
        reveal_strlit("parameter");
    }
    let mut out: Vec<Vec<char>> = Vec::new();
    scope_names_exec(d, "parameters", &mut out);
    scope_names_exec(d, "choices", &mut out);
    let vn = names_in_exec(d, "values");
    append_names(&mut out, &vn);
    let mut pp: Vec<Vec<char>> = Vec::new();
    if let Some(pj) = get_exec(d, "process") {
        if let Some(q) = get_exec(pj, "parameter") {
            if let Some(w) = str_exec(q) {
                pp.push(copy_chars(w));
            }
        }
    }
    proof {
        assert(strs(pp@) =~= process_param(*d));
    }
    append_names(&mut out, &pp);
    proof {
        assert(strs(out@) =~= outer_names(*d));
    }
    out
}

/// 記録 `d` の let の参照に、その式を代入する（[`let_expands`]）。代入できなければ `None`。
pub fn expand_lets(d: &Json) -> (r: Option<Json>)
    ensures
        r matches Some(y) ==> let_expands(*d, y),
{
    proof {
        reveal_strlit("lets");
    }
    let empty: Vec<Json> = Vec::new();
    let ls: &Vec<Json> = match present(d, "lets") {
        Some(x) => match arr_exec(x) {
            Some(xs) => xs,
            None => return None,
        },
        None => &empty,
    };
    let ms = match d {
        Json::Obj(ms) => ms,
        _ => return None,
    };
    let outer = outer_names_exec(d);
    let mut ns: Vec<Vec<char>> = Vec::new();
    let mut ebs: Vec<Json> = Vec::new();
    let mut i = 0;
    while i < ls.len()
        invariant
            i <= ls@.len(),
            ns@.len() == i,
            ebs@.len() == i,
            strs(outer@) == outer_names(*d),
            forall|q: int|
                0 <= q < i ==> #[trigger] let_expanded(
                    ls@[q],
                    strs(ns@)[q],
                    strs(ns@).take(q),
                    ebs@.take(q),
                    ebs@[q],
                ),
            forall|q: int, p: int| 0 <= q < p < i ==> #[trigger] strs(ns@)[q] != #[trigger] strs(ns@)[p],
            forall|q: int| 0 <= q < i ==> !strs(outer@).contains(#[trigger] strs(ns@)[q]),
        decreases ls.len() - i,
    {
        let (n, body) = match let_parts_exec(&ls[i]) {
            Some(x) => x,
            None => return None,
        };
        if contains_exec(&ns, n) || contains_exec(&outer, n) || !hygienic_exec(body, &ns, &ebs) {
            return None;
        }
        let eb = subst_exec(body, &ns, &ebs);
        let ghost ns0 = strs(ns@);
        let ghost ebs0 = ebs@;
        proof {
            assert(let_expanded(ls@[i as int], n@, ns0, ebs0, eb));
        }
        ns.push(copy_chars(n));
        ebs.push(eb);
        proof {
            assert(strs(ns@) =~= ns0.push(n@));
            assert(ebs@ =~= ebs0.push(eb));
            assert forall|q: int| 0 <= q <= i implies strs(ns@).take(q) =~= ns0.take(q) && ebs@.take(q) =~= ebs0.take(
                q,
            ) by {}
            assert(ns0.take(i as int) =~= ns0);
            assert(ebs0.take(i as int) =~= ebs0);
            assert forall|q: int|
                0 <= q < i + 1 implies #[trigger] let_expanded(
                ls@[q],
                strs(ns@)[q],
                strs(ns@).take(q),
                ebs@.take(q),
                ebs@[q],
            ) by {
                assert(strs(ns@).take(q) =~= ns0.take(q));
                assert(ebs@.take(q) =~= ebs0.take(q));
            }
            assert forall|q: int, p: int| 0 <= q < p < i + 1 implies #[trigger] strs(ns@)[q] != #[trigger] strs(
                ns@,
            )[p] by {
                if p == i {
                    assert(ns0[q] != n@);
                }
            }
        }
        i += 1;
    }
    let mut zs: Vec<Member> = Vec::new();
    let mut k = 0;
    while k < ms.len()
        invariant
            k <= ms@.len(),
            zs@.len() == k,
            ns@.len() == ebs@.len(),
            forall|q: int| 0 <= q < k ==> member_let(#[trigger] ms@[q], zs@[q], strs(ns@), ebs@),
        decreases ms.len() - k,
    {
        proof {
            reveal_strlit("lets");
        }
        let v = if eqk(&ms[k].key, "lets") {
            copy_exec(&ms[k].value)
        } else {
            if !hygienic_exec(&ms[k].value, &ns, &ebs) {
                return None;
            }
            subst_exec(&ms[k].value, &ns, &ebs)
        };
        zs.push(Member { key: copy_chars(&ms[k].key), value: v });
        k += 1;
    }
    let y = Json::Obj(zs);
    proof {
        assert(let_witness(strs(ns@), ebs@));
        assert(lets_expanded(ls@, strs(ns@), ebs@, outer_names(*d)));
    }
    Some(y)
}

/// 代入の文の名前と右辺（[`write_parts`]）。
fn write_parts_exec(s: &Json) -> (r: Option<(&Vec<char>, &Json)>)
    ensures
        r matches Some((n, v)) ==> write_parts(*s) == Some((n@, *v)),
{
    proof {
        reveal_strlit("write");
        reveal_strlit("depth");
        reveal_strlit("name");
        reveal_strlit("value");
    }
    let (k, w) = match one_exec(s) {
        Some(x) => x,
        None => return None,
    };
    if !eqk(k, "write") {
        return None;
    }
    match get_exec(w, "depth") {
        Some(Json::Int(0)) => {},
        _ => return None,
    }
    match (get_exec(w, "name"), get_exec(w, "value")) {
        (Some(nj), Some(v)) => match str_exec(nj) {
            Some(n) => Some((n, v)),
            None => None,
        },
        _ => None,
    }
}

/// 本体の文が2つ以上のブロックの、引数の名前と本体の文の列（[`local_block`]）。
fn local_block_exec(t: &Json) -> (r: Option<(Vec<Vec<char>>, &Vec<Json>)>)
    ensures
        match r {
            Some((ps, xs)) => xs@.len() >= 2 && local_block(*t) == Some(
                (strs(ps@), xs@.take(xs@.len() - 1), xs@[xs@.len() - 1]),
            ),
            None => local_block(*t) is None,
        },
{
    let (ps, body) = match block_parts_exec(t) {
        Some(x) => x,
        None => return None,
    };
    match arr_exec(body) {
        Some(xs) => if xs.len() >= 2 {
            Some((ps, xs))
        } else {
            None
        },
        None => None,
    }
}

/// 本体の途中の代入を、名前の参照に代入する（[`localized`]）。代入できなければ `None`。
pub fn localize(t: &Json) -> (r: Option<Json>)
    ensures
        r matches Some(x) ==> localized(*t, x),
    decreases t,
{
    proof {
        lemma_children_dec(*t);
    }
    if let Some((ps, xs)) = local_block_exec(t) {
        return localize_block(t, &ps, xs);
    }
    match t {
        Json::Arr(xs) => {
            let mut ys: Vec<Json> = Vec::new();
            let mut i = 0;
            while i < xs.len()
                invariant
                    i <= xs@.len(),
                    ys@.len() == i,
                    *t == Json::Arr(*xs),
                    forall|q: int| 0 <= q < xs@.len() ==> decreases_to!(*t => #[trigger] xs@[q]),
                    forall|q: int| 0 <= q < i ==> localized(#[trigger] xs@[q], ys@[q]),
                decreases xs.len() - i,
            {
                match localize(&xs[i]) {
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
                    *t == Json::Obj(*ms),
                    forall|q: int| 0 <= q < ms@.len() ==> decreases_to!(*t => (#[trigger] ms@[q]).value),
                    forall|q: int|
                        0 <= q < i ==> (#[trigger] ms@[q]).key@ == ns@[q].key@ && localized(ms@[q].value, ns@[q].value),
                decreases ms.len() - i,
            {
                match localize(&ms[i].value) {
                    Some(v) => ns.push(Member { key: copy_chars(&ms[i].key), value: v }),
                    None => return None,
                }
                i += 1;
            }
            Some(Json::Obj(ns))
        },
        _ => Some(copy_exec(t)),
    }
}

/// 本体の途中に代入のあるブロック `t`（引数 `ps`、本体の文 `xs`）の、代入を最後の式に代入したブロック。
fn localize_block(t: &Json, ps: &Vec<Vec<char>>, xs: &Vec<Json>) -> (r: Option<Json>)
    requires
        xs@.len() >= 2,
        local_block(*t) == Some((strs(ps@), xs@.take(xs@.len() - 1), xs@[xs@.len() - 1])),
    ensures
        r matches Some(x) ==> localized(*t, x),
{
    let k = xs.len() - 1;
    let ghost ws = xs@.take(k as int);
    let mut ns: Vec<Vec<char>> = Vec::new();
    let mut ebs: Vec<Json> = Vec::new();
    let mut i = 0;
    while i < k
        invariant
            k == xs@.len() - 1,
            ws == xs@.take(k as int),
            i <= k,
            ns@.len() == i,
            ebs@.len() == i,
            forall|q: int| 0 <= q < i ==> #[trigger] local_substituted(ws[q], strs(ns@), q, ebs@),
            forall|q: int, p: int| 0 <= q < p < i ==> #[trigger] strs(ns@)[q] != #[trigger] strs(ns@)[p],
            forall|q: int| 0 <= q < i ==> !strs(ps@).contains(#[trigger] strs(ns@)[q]),
        decreases k - i,
    {
        let (n, v) = match write_parts_exec(&xs[i]) {
            Some(x) => x,
            None => return None,
        };
        if contains_exec(&ns, n) || contains_exec(ps, n) || !hygienic_exec(v, &ns, &ebs) {
            return None;
        }
        let eb = subst_exec(v, &ns, &ebs);
        let ghost ns0 = strs(ns@);
        let ghost ebs0 = ebs@;
        ns.push(copy_chars(n));
        ebs.push(eb);
        proof {
            assert(ws[i as int] == xs@[i as int]);
            assert(strs(ns@) =~= ns0.push(n@));
            assert(ebs@ =~= ebs0.push(eb));
            assert forall|q: int| 0 <= q <= i implies strs(ns@).take(q) =~= ns0.take(q) && ebs@.take(q) =~= ebs0.take(
                q,
            ) by {}
            assert(ns0.take(i as int) =~= ns0);
            assert(ebs0.take(i as int) =~= ebs0);
            assert forall|q: int| 0 <= q < i + 1 implies #[trigger] local_substituted(ws[q], strs(ns@), q, ebs@) by {
                assert(strs(ns@).take(q) =~= ns0.take(q));
                assert(ebs@.take(q) =~= ebs0.take(q));
                if q < i {
                    assert(local_substituted(ws[q], ns0, q, ebs0));
                }
            }
            assert forall|q: int, p: int| 0 <= q < p < i + 1 implies #[trigger] strs(ns@)[q] != #[trigger] strs(
                ns@,
            )[p] by {
                if p == i {
                    assert(ns0[q] != n@);
                }
            }
        }
        i += 1;
    }
    // 右辺は、自分と後の代入の名前を参照しない。
    let mut i = 0;
    while i < k
        invariant
            k == xs@.len() - 1,
            ws == xs@.take(k as int),
            i <= k,
            ns@.len() == k,
            forall|q: int| 0 <= q < i ==> #[trigger] local_fresh(ws[q], strs(ns@), q),
        decreases k - i,
    {
        let (_n, v) = match write_parts_exec(&xs[i]) {
            Some(x) => x,
            None => return None,
        };
        let mut names: Vec<Vec<char>> = Vec::new();
        collect_mentions(v, &mut names);
        let mut j = i;
        while j < k
            invariant
                i <= j <= k,
                ns@.len() == k,
                forall|w: Seq<char>| mentions(*v, w) ==> #[trigger] strs(names@).contains(w),
                forall|p: int| i <= p < j ==> !mentions(*v, #[trigger] strs(ns@)[p]),
            decreases k - j,
        {
            if contains_exec(&names, &ns[j]) {
                return None;
            }
            j += 1;
        }
        proof {
            assert(ws[i as int] == xs@[i as int]);
            assert(local_fresh(ws[i as int], strs(ns@), i as int));
        }
        i += 1;
    }
    let e = &xs[k];
    if !hygienic_exec(e, &ns, &ebs) {
        return None;
    }
    let (ms, bs) = match t {
        Json::Obj(ms) => if ms.len() == 1 {
            match &ms[0].value {
                Json::Obj(bs) => (ms, bs),
                _ => return None,
            }
        } else {
            return None;
        },
        _ => return None,
    };
    let mut cs: Vec<Member> = Vec::new();
    let mut q = 0;
    while q < bs.len()
        invariant
            q <= bs@.len(),
            cs@.len() == q,
            ns@.len() == ebs@.len(),
            forall|p: int| 0 <= p < q ==> body_member(#[trigger] bs@[p], cs@[p], *e, strs(ns@), ebs@),
        decreases bs.len() - q,
    {
        proof {
            reveal_strlit("body");
        }
        let v = if eqk(&bs[q].key, "body") {
            let mut ys: Vec<Json> = Vec::new();
            ys.push(subst_exec(e, &ns, &ebs));
            Json::Arr(ys)
        } else {
            copy_exec(&bs[q].value)
        };
        cs.push(Member { key: copy_chars(&bs[q].key), value: v });
        q += 1;
    }
    let mut zs: Vec<Member> = Vec::new();
    zs.push(Member { key: copy_chars(&ms[0].key), value: Json::Obj(cs) });
    let x = Json::Obj(zs);
    proof {
        assert(let_witness(strs(ns@), ebs@));
        assert forall|q: int| 0 <= q < ws.len() implies #[trigger] local_expanded(ws[q], strs(ns@), q, ebs@) by {
            assert(local_substituted(ws[q], strs(ns@), q, ebs@));
            assert(local_fresh(ws[q], strs(ns@), q));
        }
        assert(locals_expanded(ws, strs(ns@), ebs@, strs(ps@)));
        assert(block_with_body(*t, x, *e, strs(ns@), ebs@));
    }
    Some(x)
}

} // verus!
