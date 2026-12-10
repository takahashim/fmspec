//! 式ブロックの構文木とIRのJSONの対応の検査。
//!
//! [`check_declarations`] は、宣言の記録ごとに、対応を確かめた（[`AstCheck::Verified`]）、
//! 対応を定めていない構文を含む（[`AstCheck::Unsupported`]）、対応しない（[`AstCheck::Mismatch`]）のどれかを返す。
//! `Verified` なら [`crate::ir::ast::decl_rel`] が成り立つ。`Unsupported` と `Mismatch` は何も主張しない。

#[cfg(verus_keep_ghost)]
use crate::ir::ast::{action_cx, gblock_rel, guard_act_rel, index_ref, outer_rel, str_list};
#[cfg(verus_keep_ghost)]
use crate::ir::ast::{action_kind, arm_rel, output_rel, update_rel, value_rel};
#[cfg(verus_keep_ghost)]
use crate::ir::ast::{args_rel, ast_rel, bin_rel, binary_key, block_rel, call_rel, decl_rel, function_key, integer_of};
#[cfg(verus_keep_ghost)]
use crate::ir::ast::{assoc_rel, entry_rel, field_name, key_index, list_value_rel, map_rel};
#[cfg(verus_keep_ghost)]
use crate::ir::ast::{base_type_rel, int_type_is, is_type, range_of, type_call, type_rel};
#[cfg(verus_keep_ghost)]
use crate::ir::ast::{bound_names, count_of, count_terms, dec, digit};
#[cfg(verus_keep_ghost)]
use crate::ir::ast::{built_field_rel, built_rel, built_scalar_rel, built_value_rel, lit_kind, lit_rel, values_of};
#[cfg(verus_keep_ghost)]
use crate::ir::ast::{call_args, call_name, unary_key, AstCtx, Bound};
#[cfg(verus_keep_ghost)]
use crate::ir::ast::{cblock_rel, contract_rel, empty_ref, on_next, post_rel, with_post};
#[cfg(verus_keep_ghost)]
use crate::ir::ast::{choice_rel, conj_left, domain_cx, domain_rel, guard_prefix};
#[cfg(verus_keep_ghost)]
use crate::ir::ast::{decreases_parts, fn_body, fn_bound, fn_cx, func_decl_rel, function_of, kind_of};
#[cfg(verus_keep_ghost)]
use crate::ir::ast::{enum_variant, goto_chain, goto_rel};
#[cfg(verus_keep_ghost)]
use crate::ir::ast::{enum_variants, phase_ok, phases_ok, state_enum};
#[cfg(verus_keep_ghost)]
use crate::ir::ast::{fn_call_rel, method_key, minmax_key, nary_key, nary_rel};
#[cfg(verus_keep_ghost)]
use crate::ir::ast::{fresh, inst_name, instance_of, instances, iter_block};
#[cfg(verus_keep_ghost)]
use crate::ir::ast::{instance_number, ir_fresh, quant_rel};
#[cfg(verus_keep_ghost)]
use crate::ir::ast::{ir_op, method_rel, name_of, names_in, node_rel, on_state, pair_rel, receiver_rel, symbol_of};
#[cfg(verus_keep_ghost)]
use crate::ir::ast::{iter_cx, iter_rel, iter_terms, lemma_iter_body_dec, lookup, member_rel, plain_call, proc_count};
#[cfg(verus_keep_ghost)]
use crate::ir::ast::{migration_of, phase_eq, phase_list, phase_name, phase_rel, phases_of};
#[cfg(verus_keep_ghost)]
use crate::ir::ast::{monitor_init, monitor_parts, wrapped_of};
#[cfg(verus_keep_ghost)]
use crate::ir::ast::{pair_key, record_rel, set_ctor};
#[cfg(verus_keep_ghost)]
use crate::ir::ast::{proc_counts, proc_names, process_of, procs_ok, term_body, var_of, with_bound};
#[cfg(verus_keep_ghost)]
use crate::ir::ast::{proc_scope, user_guard};
#[cfg(verus_keep_ghost)]
use crate::ir::ast::{qualified_name, qualifier_of};
use crate::ir::ast_expand::{expand_all, expand_lets, localize};
#[cfg(verus_keep_ghost)]
use crate::ir::ast_expand::{expands, let_expands, localized};
#[cfg(verus_keep_ghost)]
use crate::ir::ir::{lemma_arr_dec, lemma_get_dec, lemma_one_dec};
#[cfg(verus_keep_ghost)]
use crate::ir::ir_json::one;
#[cfg(verus_keep_ghost)]
use crate::ir::ir_json::{absent, arr, at, get, index_of, lemma_index_of, nat_of, opt_arr, str_of, strs};
use crate::ir::ir_json::{arr_exec, chars_eq, copy_chars, eqk, get_exec, index_of_exec, is_nat, one_exec, present};
use crate::ir::ir_json::{str_exec, Json};
use vstd::prelude::*;

verus! {

/// 宣言の記録の検査の結果。
pub enum AstCheck {
    /// 対応を確かめた。
    Verified,
    /// 対応を定めていない構文を含むので、確かめていない。
    Unsupported,
    /// 対応しない。
    Mismatch,
}

/// ブロックの引数（[`Bound`] の実行版）。名前は構文木とIRの文字列を指す。`ir` は、なければ空の列を表す。
#[derive(Clone, Copy)]
pub struct BoundExec<'a> {
    pub name: &'a Vec<char>,
    pub process: &'a Vec<char>,
    pub id: usize,
    pub number: bool,
    pub quant: bool,
    pub ir: Option<&'a Vec<char>>,
}

pub open spec fn opt_chars<'a>(o: Option<&'a Vec<char>>) -> Seq<char> {
    match o {
        Some(v) => v@,
        None => Seq::empty(),
    }
}

pub open spec fn bound_view<'a>(b: BoundExec<'a>) -> Bound {
    Bound {
        name: b.name@,
        process: b.process@,
        id: b.id as nat,
        number: b.number,
        quant: b.quant,
        ir: opt_chars(b.ir),
    }
}

pub open spec fn bounds<'a>(bs: Seq<BoundExec<'a>>) -> Seq<Bound> {
    bs.map_values(|b: BoundExec<'a>| bound_view(b))
}

pub open spec fn nats(v: Seq<usize>) -> Seq<nat> {
    v.map_values(|c: usize| c as nat)
}

/// 式を読む文脈（[`AstCtx`] の実行版）。
pub struct Cx<'a> {
    pub p: &'a Vec<char>,
    pub states: &'a Vec<Vec<char>>,
    pub consts: &'a Vec<Vec<char>>,
    pub procs: &'a Vec<Vec<char>>,
    pub counts: &'a Vec<usize>,
    pub binds: Vec<BoundExec<'a>>,
    pub params: &'a Vec<Vec<char>>,
    pub locals: &'a Vec<Vec<char>>,
    pub choices: &'a Vec<Vec<char>>,
    pub post: &'a Vec<Vec<char>>,
    pub vnames: &'a Vec<Vec<char>>,
    pub vals: &'a Vec<Json>,
    pub phases: &'a Vec<Json>,
    pub pname: &'a Vec<char>,
    pub pid: usize,
    pub pparam: &'a Vec<char>,
    pub plocals: &'a Vec<Vec<char>>,
}

pub open spec fn actx<'a>(cx: Cx<'a>) -> AstCtx {
    AstCtx {
        param: cx.p@,
        states: strs(cx.states@),
        consts: strs(cx.consts@),
        procs: strs(cx.procs@),
        counts: nats(cx.counts@),
        binds: bounds(cx.binds@),
        params: strs(cx.params@),
        locals: strs(cx.locals@),
        choices: strs(cx.choices@),
        post: strs(cx.post@),
        vnames: strs(cx.vnames@),
        vals: cx.vals@,
        phases: cx.phases@,
        pname: cx.pname@,
        pid: cx.pid as nat,
        pparam: cx.pparam@,
        plocals: strs(cx.plocals@),
    }
}

/// 文脈に引数を足す（[`with_bound`] の実行版）。
fn push_bound<'a>(cx: &Cx<'a>, b: BoundExec<'a>) -> (r: Cx<'a>)
    ensures
        actx(r) == with_bound(actx(*cx), bound_view(b)),
{
    let mut bs: Vec<BoundExec<'a>> = Vec::new();
    let mut i = 0;
    while i < cx.binds.len()
        invariant
            i <= cx.binds@.len(),
            bs@ == cx.binds@.subrange(0, i as int),
        decreases cx.binds.len() - i,
    {
        bs.push(cx.binds[i]);
        i += 1;
    }
    bs.push(b);
    proof {
        assert(bs@ =~= cx.binds@.push(b));
        assert(bounds(bs@) =~= bounds(cx.binds@).push(bound_view(b)));
    }
    Cx {
        p: cx.p,
        states: cx.states,
        consts: cx.consts,
        procs: cx.procs,
        counts: cx.counts,
        binds: bs,
        params: cx.params,
        locals: cx.locals,
        choices: cx.choices,
        post: cx.post,
        vnames: cx.vnames,
        vals: cx.vals,
        phases: cx.phases,
        pname: cx.pname,
        pid: cx.pid,
        pparam: cx.pparam,
        plocals: cx.plocals,
    }
}

/// 名前 `w` の引数（[`lookup`] の実行版）。
fn lookup_exec<'a>(cx: &Cx<'a>, w: &Vec<char>) -> (r: Option<BoundExec<'a>>)
    ensures
        match r {
            Some(b) => lookup(actx(*cx), w@) == Some(bound_view(b)),
            None => lookup(actx(*cx), w@) is None && index_of(bound_names(actx(*cx).binds), w@) is None,
        },
{
    let ghost names = bound_names(bounds(cx.binds@));
    let mut i = 0;
    while i < cx.binds.len()
        invariant
            i <= cx.binds@.len(),
            names == bound_names(bounds(cx.binds@)),
            forall|q: int| 0 <= q < i ==> names[q] != w@,
        decreases cx.binds.len() - i,
    {
        if chars_eq(cx.binds[i].name, w) {
            proof {
                lemma_index_of(names, w@, i as int);
            }
            return Some(cx.binds[i]);
        }
        i += 1;
    }
    proof {
        lemma_index_of(names, w@, i as int);
    }
    None
}

/// 名前 `w` を新しく束縛できるか（[`fresh`] の実行版）。
fn fresh_exec<'a>(cx: &Cx<'a>, w: &Vec<char>) -> (r: bool)
    ensures
        r ==> fresh(actx(*cx), w@),
{
    !chars_eq(w, cx.p) && lookup_exec(cx, w).is_none() && index_of_exec(cx.params, w).is_none() && index_of_exec(
        cx.locals,
        w,
    ).is_none() && index_of_exec(cx.post, w).is_none()
}

/// IRの式が `{key: i}` か（[`index_ref`]）。
fn is_index_ref(e: &Json, key: &str, i: usize) -> (r: bool)
    requires
        key.is_ascii(),
    ensures
        r ==> index_ref(*e, key@) == Some(i as nat),
{
    match one_exec(e) {
        Some((k, x)) => eqk(k, key) && is_nat(x, i),
        None => false,
    }
}

/// 操作の外側の名前が、IRの式 `e` を表すかを確かめる（[`outer_rel`]）。
fn check_outer<'a>(w: &Vec<char>, e: &Json, cx: &Cx<'a>) -> (r: AstCheck)
    ensures
        r is Verified ==> outer_rel(w@, *e, actx(*cx)),
{
    proof {
        reveal_strlit("param");
        reveal_strlit("choice");
        reveal_strlit("int");
    }
    match index_of_exec(cx.params, w) {
        Some(i) => if is_index_ref(e, "param", i) {
            AstCheck::Verified
        } else {
            AstCheck::Mismatch
        },
        None => match index_of_exec(cx.locals, w) {
            Some(_) => match index_of_exec(cx.choices, w) {
                Some(j) => if is_index_ref(e, "choice", j) {
                    AstCheck::Verified
                } else {
                    AstCheck::Mismatch
                },
                None => AstCheck::Mismatch,
            },
            None => if cx.pparam.len() > 0 && chars_eq(w, cx.pparam) {
                match one_exec(e) {
                    Some((key, x)) => match x {
                        Json::Int(m) => if eqk(key, "int") && *m >= 0 && (*m as i128) == (cx.pid as i128) {
                            AstCheck::Verified
                        } else {
                            AstCheck::Mismatch
                        },
                        _ => AstCheck::Mismatch,
                    },
                    None => AstCheck::Mismatch,
                }
            } else {
                check_built(w, e, cx)
            },
        },
    }
}

/// `s` が `pre` で始まるか。
fn starts_with_exec(s: &Vec<char>, pre: &Vec<char>) -> (r: bool)
    ensures
        r == (s@.len() >= pre@.len() && s@.take(pre@.len() as int) == pre@),
{
    if s.len() < pre.len() {
        return false;
    }
    let mut i = 0;
    while i < pre.len()
        invariant
            i <= pre@.len(),
            pre@.len() <= s@.len(),
            forall|q: int| 0 <= q < i ==> s@[q] == pre@[q],
        decreases pre.len() - i,
    {
        if s[i] != pre[i] {
            proof {
                assert(s@.take(pre@.len() as int)[i as int] != pre@[i as int]);
            }
            return false;
        }
        i += 1;
    }
    proof {
        assert(s@.take(pre@.len() as int) =~= pre@);
    }
    true
}

/// 記録のプロセスの名前、インスタンスの番号、プロセスのブロックの引数、ローカル変数（[`proc_scope`]）。
fn proc_scope_exec(d: &Json, act: &Json) -> (r: Option<(Vec<char>, usize, Vec<char>, Vec<Vec<char>>)>)
    ensures
        r matches Some((pn, pid, pp, pl)) ==> proc_scope(*d, *act) == Some((pn@, pid as nat, pp@, strs(pl@))),
{
    proof {
        reveal_strlit("process");
        reveal_strlit("name");
        reveal_strlit("instance");
        reveal_strlit("parameter");
        reveal_strlit("locals");
    }
    let pj = match present(d, "process") {
        None => {
            let pn: Vec<char> = Vec::new();
            let pp: Vec<char> = Vec::new();
            let pl: Vec<Vec<char>> = Vec::new();
            proof {
                assert(strs(pl@) =~= Seq::<Seq<char>>::empty());
                assert(pn@ =~= Seq::<char>::empty());
                assert(pp@ =~= Seq::<char>::empty());
            }
            return Some((pn, 0, pp, pl));
        },
        Some(pj) => pj,
    };
    let pn = match get_exec(pj, "name") {
        Some(x) => match str_exec(x) {
            Some(s) => copy_chars(s),
            None => return None,
        },
        None => return None,
    };
    let pid = match get_exec(pj, "instance") {
        Some(Json::Int(n)) => if *n >= 0 && *n <= 1000000 {
            *n as usize
        } else {
            return None;
        },
        _ => return None,
    };
    let pp = match get_exec(pj, "parameter") {
        Some(x) => match str_exec(x) {
            Some(s) => copy_chars(s),
            None => return None,
        },
        None => return None,
    };
    let pl = match get_exec(pj, "locals") {
        Some(x) => match str_list_exec(x) {
            Some(v) => v,
            None => return None,
        },
        None => return None,
    };
    if pn.len() == 0 {
        return None;
    }
    let empty: Vec<char> = Vec::new();
    let pre = inst_name_exec(&pn, pid, &empty);
    let name = name_of_exec(act);
    if !starts_with_exec(&name, &pre) {
        return None;
    }
    proof {
        assert(empty@ =~= Seq::<char>::empty());
    }
    Some((pn, pid, pp, pl))
}

/// 操作の guard のうち、式ブロックが対応する部分（[`user_guard`]）。
fn user_guard_exec<'b>(d: &Json, act: &'b Json) -> (r: Option<&'b Json>)
    ensures
        r matches Some(g) ==> get(*act, "guard"@) is Some && user_guard(*d, *act) == Some(*g),
{
    proof {
        reveal_strlit("guard");
        reveal_strlit("process");
        reveal_strlit("all");
        reveal_strlit("prefix");
    }
    let g = match get_exec(act, "guard") {
        Some(g) => g,
        None => return None,
    };
    if present(d, "process").is_none() && present(d, "prefix").is_none() {
        return Some(g);
    }
    let k: usize = match get_exec(d, "prefix") {
        None => 1,
        Some(Json::Int(n)) => if 0 <= *n && *n <= 1000000 {
            *n as usize
        } else {
            return None;
        },
        Some(_) => return None,
    };
    proof {
        assert(guard_prefix(*d) == Some(k as nat));
    }
    match ir_op_exec(g, "all") {
        Some(ys) => if ys.len() == k + 1 {
            Some(&ys[k])
        } else {
            None
        },
        None => None,
    }
}

/// 構築時の値の名前が、IRの式 `e` を表すかを確かめる（[`built_rel`]）。
fn check_built<'a>(w: &Vec<char>, e: &Json, cx: &Cx<'a>) -> (r: AstCheck)
    ensures
        r is Verified ==> built_rel(w@, *e, actx(*cx)),
{
    proof {
        reveal_strlit("value");
    }
    if chars_eq(w, cx.p) {
        return AstCheck::Unsupported;
    }
    let i = match index_of_exec(cx.vnames, w) {
        Some(i) => i,
        None => return AstCheck::Unsupported,
    };
    if i >= cx.vals.len() {
        return AstCheck::Mismatch;
    }
    let v = match get_exec(&cx.vals[i], "value") {
        Some(v) => v,
        None => return AstCheck::Mismatch,
    };
    match one_exec(v) {
        Some((k, b)) => check_built_value(k, b, e),
        None => AstCheck::Mismatch,
    }
}

/// 構築時の値が、IRの式 `e` を表すかを確かめる（[`built_value_rel`]）。
fn check_built_value(k: &Vec<char>, b: &Json, e: &Json) -> (r: AstCheck)
    ensures
        r is Verified ==> built_value_rel(k@, *b, *e),
{
    proof {
        reveal_strlit("set");
        reveal_strlit("of");
        reveal_strlit("items");
        reveal_strlit("nil");
        reveal_strlit("hash");
    }
    if is_lit_kind(k) || eqk(k, "nil") {
        return check_built_scalar(k, b, e);
    }
    if eqk(k, "hash") {
        return check_built_record(b, e);
    }
    if !eqk(k, "set") {
        return AstCheck::Mismatch;
    }
    let vs = match arr_exec(b) {
        Some(vs) => vs,
        None => return AstCheck::Mismatch,
    };
    let (key, o) = match one_exec(e) {
        Some(x) => x,
        None => return AstCheck::Mismatch,
    };
    if !eqk(key, "set") || get_exec(o, "of").is_none() {
        return AstCheck::Mismatch;
    }
    let ys = match get_exec(o, "items") {
        Some(it) => match arr_exec(it) {
            Some(ys) => ys,
            None => return AstCheck::Mismatch,
        },
        None => return AstCheck::Mismatch,
    };
    if ys.len() != vs.len() {
        return AstCheck::Mismatch;
    }
    let mut i = 0;
    while i < vs.len()
        invariant
            i <= vs@.len(),
            ys@.len() == vs@.len(),
            forall|q: int|
                0 <= q < i ==> (one(#[trigger] vs@[q]) matches Some((k2, b2)) && lit_kind(k2) && lit_rel(k2, b2, ys@[q])),
        decreases vs.len() - i,
    {
        let (k2, b2) = match one_exec(&vs[i]) {
            Some(x) => x,
            None => return AstCheck::Mismatch,
        };
        if !is_lit_kind(k2) {
            return AstCheck::Mismatch;
        }
        match check_lit(k2, b2, &ys[i]) {
            AstCheck::Verified => {},
            other => return other,
        }
        i += 1;
    }
    AstCheck::Verified
}

/// 構築時の値の、リテラルか nil が、IRの式 `e` を表すかを確かめる（[`built_scalar_rel`]）。
fn check_built_scalar(k: &Vec<char>, b: &Json, e: &Json) -> (r: AstCheck)
    ensures
        r is Verified ==> built_scalar_rel(k@, *b, *e),
{
    proof {
        reveal_strlit("nil");
        reveal_strlit("none");
    }
    if is_lit_kind(k) {
        return check_lit(k, b, e);
    }
    if !eqk(k, "nil") {
        return AstCheck::Mismatch;
    }
    match one_exec(e) {
        Some((key, _)) => if eqk(key, "none") {
            AstCheck::Verified
        } else {
            AstCheck::Mismatch
        },
        None => AstCheck::Mismatch,
    }
}

/// 構築時の値の Hash が、IRの Record の値 `e` を表すかを確かめる（[`built_value_rel`] の `hash`）。
fn check_built_record(b: &Json, e: &Json) -> (r: AstCheck)
    ensures
        r is Verified ==> built_value_rel("hash"@, *b, *e),
{
    proof {
        reveal_strlit("record");
        reveal_strlit("expr");
        reveal_strlit("hash");
        reveal_strlit("nil");
    }
    let ps = match arr_exec(b) {
        Some(ps) => ps,
        None => return AstCheck::Mismatch,
    };
    let (k, f) = match one_exec(e) {
        Some(x) => x,
        None => return AstCheck::Mismatch,
    };
    let fs = match (eqk(k, "record"), arr_exec(f)) {
        (true, Some(fs)) => fs,
        _ => return AstCheck::Mismatch,
    };
    if ps.len() != fs.len() {
        return AstCheck::Mismatch;
    }
    let mut i = 0;
    while i < fs.len()
        invariant
            i <= fs@.len(),
            fs@.len() == ps@.len(),
            arr(*b) == Some(ps@),
            one(*e) == Some((k@, *f)),
            k@ == "record"@,
            arr(*f) == Some(fs@),
            forall|q: int, t: int| 0 <= q < t < i ==> #[trigger] field_name(fs@[q]) != #[trigger] field_name(fs@[t]),
            forall|q: int|
                0 <= q < i ==> (#[trigger] field_name(fs@[q]) matches Some(l) && (key_index(ps@, l, 0) matches Some(j)
                    && j < ps@.len() && built_field_rel(ps@[j as int], fs@[q]))),
        decreases fs.len() - i,
    {
        let j = match field_pair(ps, fs, i) {
            Some(j) => j,
            None => return AstCheck::Mismatch,
        };
        let kv = match arr_exec(&ps[j]) {
            Some(kv) => kv,
            None => return AstCheck::Mismatch,
        };
        if kv.len() != 2 {
            return AstCheck::Mismatch;
        }
        proof {
            reveal_strlit("expr");
        }
        let x = match get_exec(&fs[i], "expr") {
            Some(x) => x,
            None => return AstCheck::Mismatch,
        };
        match one_exec(&kv[1]) {
            Some((k2, b2)) => match check_built_scalar(k2, b2, x) {
                AstCheck::Verified => {},
                other => return other,
            },
            None => return AstCheck::Mismatch,
        }
        proof {
            assert(built_field_rel(ps@[j as int], fs@[i as int]));
            assert forall|q: int, t: int| 0 <= q < t < i + 1 implies #[trigger] field_name(fs@[q]) != #[trigger] field_name(
                fs@[t],
            ) by {
                if t == i {
                    assert(field_name(fs@[q]) != field_name(fs@[i as int]));
                }
            }
        }
        i += 1;
    }
    AstCheck::Verified
}

/// 宣言の記録の、構築時の値の列（[`values_of`]）。なければ `empty`。列でなければ `None`。
pub(crate) fn values_exec<'b>(d: &'b Json, empty: &'b Vec<Json>) -> (r: Option<&'b Vec<Json>>)
    requires
        empty@.len() == 0,
    ensures
        r matches Some(v) ==> v@ == values_of(*d),
{
    proof {
        reveal_strlit("values");
    }
    match present(d, "values") {
        None => {
            proof {
                assert(empty@ =~= values_of(*d));
            }
            Some(empty)
        },
        Some(x) => arr_exec(x),
    }
}

/// 宣言の記録の、移行の段階の列（[`phases_of`] の実行版）。
fn phases_exec<'b>(d: &'b Json, empty: &'b Vec<Json>) -> (r: Option<&'b Vec<Json>>)
    requires
        empty@.len() == 0,
    ensures
        r matches Some(v) ==> v@ == phases_of(*d),
{
    proof {
        reveal_strlit("phases");
    }
    match present(d, "phases") {
        None => {
            proof {
                assert(empty@ =~= phases_of(*d));
            }
            Some(empty)
        },
        Some(x) => arr_exec(x),
    }
}

/// リテラルの節点の種類か（[`lit_kind`]）。
fn is_lit_kind(k: &Vec<char>) -> (r: bool)
    ensures
        r == lit_kind(k@),
{
    proof {
        reveal_strlit("integer");
        reveal_strlit("true");
        reveal_strlit("false");
        reveal_strlit("symbol");
    }
    eqk(k, "integer") || eqk(k, "true") || eqk(k, "false") || eqk(k, "symbol")
}

/// IRの式が `{key: {}}` か（[`empty_ref`]）。
fn is_empty_ref(e: &Json, key: &str) -> (r: bool)
    requires
        key.is_ascii(),
    ensures
        r ==> empty_ref(*e, key@),
{
    match one_exec(e) {
        Some((k, x)) => eqk(k, key) && match x {
            Json::Obj(ms) => ms.len() == 0,
            _ => false,
        },
        None => false,
    }
}

/// ブロックの引数でない名前が、IRの式 `e` を表すかを確かめる（[`post_rel`]）。
fn check_post<'a>(w: &Vec<char>, e: &Json, cx: &Cx<'a>) -> (r: AstCheck)
    ensures
        r is Verified ==> post_rel(w@, *e, actx(*cx)),
{
    proof {
        reveal_strlit("output");
    }
    match index_of_exec(cx.post, w) {
        Some(j) => if j == 1 && is_empty_ref(e, "output") {
            AstCheck::Verified
        } else {
            AstCheck::Mismatch
        },
        None => check_outer(w, e, cx),
    }
}

/// IRの名前 `n` が、外側の量化のIRの名前と重ならないか（[`ir_fresh`] の実行版）。
fn ir_fresh_exec<'a>(cx: &Cx<'a>, n: &Vec<char>) -> (r: bool)
    ensures
        r ==> ir_fresh(actx(*cx), n@),
{
    let mut i = 0;
    while i < cx.binds.len()
        invariant
            i <= cx.binds@.len(),
            forall|q: int| 0 <= q < i && #[trigger] bounds(cx.binds@)[q].quant ==> bounds(cx.binds@)[q].ir != n@,
        decreases cx.binds.len() - i,
    {
        let bd = cx.binds[i];
        if bd.quant {
            match bd.ir {
                Some(v) => if chars_eq(v, n) {
                    return false;
                },
                None => if n.len() == 0 {
                    return false;
                },
            }
        }
        i += 1;
    }
    true
}

/// プロセス `pn` のインスタンスの数（[`proc_count`] の実行版）。
fn proc_count_exec<'a>(cx: &Cx<'a>, pn: &Vec<char>) -> (r: Option<usize>)
    ensures
        match r {
            Some(n) => proc_count(actx(*cx), pn@) == Some(n as nat),
            None => proc_count(actx(*cx), pn@) is None,
        },
{
    match index_of_exec(cx.procs, pn) {
        Some(i) => if i < cx.counts.len() {
            Some(cx.counts[i])
        } else {
            None
        },
        None => None,
    }
}

fn digit_exec(d: usize) -> (r: char)
    requires
        d < 10,
    ensures
        r == digit(d as nat),
{
    if d == 0 {
        '0'
    } else if d == 1 {
        '1'
    } else if d == 2 {
        '2'
    } else if d == 3 {
        '3'
    } else if d == 4 {
        '4'
    } else if d == 5 {
        '5'
    } else if d == 6 {
        '6'
    } else if d == 7 {
        '7'
    } else if d == 8 {
        '8'
    } else {
        '9'
    }
}

/// 10進の表記（[`dec`] の実行版）。
fn dec_exec(k: usize) -> (r: Vec<char>)
    ensures
        r@ == dec(k as nat),
    decreases k,
{
    if k < 10 {
        let mut v = Vec::new();
        v.push(digit_exec(k));
        proof {
            assert(v@ =~= seq![digit(k as nat)]);
        }
        v
    } else {
        let mut v = dec_exec(k / 10);
        v.push(digit_exec(k % 10));
        v
    }
}

fn append(out: &mut Vec<char>, s: &Vec<char>)
    ensures
        final(out)@ == old(out)@ + s@,
{
    let ghost before = out@;
    let mut i = 0;
    while i < s.len()
        invariant
            i <= s@.len(),
            out@ == before + s@.subrange(0, i as int),
        decreases s.len() - i,
    {
        out.push(s[i]);
        proof {
            assert(before + s@.subrange(0, i as int + 1) =~= (before + s@.subrange(0, i as int)).push(s@[i as int]));
        }
        i += 1;
    }
    proof {
        assert(s@.subrange(0, s@.len() as int) =~= s@);
    }
}

/// インスタンスの状態変数の名前（[`inst_name`] の実行版）。
fn inst_name_exec(pn: &Vec<char>, id: usize, x: &Vec<char>) -> (r: Vec<char>)
    ensures
        r@ == inst_name(pn@, id as nat, x@),
{
    let mut out = copy_chars(pn);
    out.push('[');
    append(&mut out, &dec_exec(id));
    out.push(']');
    out.push('.');
    append(&mut out, x);
    proof {
        assert(out@ =~= inst_name(pn@, id as nat, x@));
    }
    out
}

fn pc_chars() -> (r: Vec<char>)
    ensures
        r@ == "pc"@,
{
    proof {
        reveal_strlit("pc");
    }
    let mut v = Vec::new();
    v.push('p');
    v.push('c');
    proof {
        assert(v@ =~= "pc"@);
    }
    v
}

/// IRの式が `{"var": i}` か。
fn is_var(e: &Json, i: usize) -> (r: bool)
    ensures
        r ==> var_of(*e) == Some(i as nat),
{
    proof {
        reveal_strlit("var");
    }
    match one_exec(e) {
        Some((k, x)) => eqk(k, "var") && is_nat(x, i),
        None => false,
    }
}

/// ブロックを持たず安全参照でない呼び出しの、名前と引数（[`plain_call`]）。
fn plain_parts(c: &Json) -> (r: Option<(&Vec<char>, &Vec<Json>)>)
    ensures
        match r {
            Some((name, args)) => plain_call(*c) && call_name(*c) == name@ && call_args(*c) == args@,
            None => !plain_call(*c),
        },
{
    proof {
        reveal_strlit("block");
        reveal_strlit("safe_navigation");
        reveal_strlit("name");
        reveal_strlit("arguments");
    }
    if present(c, "block").is_some() {
        return None;
    }
    match get_exec(c, "safe_navigation") {
        Some(Json::Bool(false)) => {},
        _ => return None,
    }
    let name = match get_exec(c, "name") {
        Some(x) => match str_exec(x) {
            Some(s) => s,
            None => return None,
        },
        None => return None,
    };
    let args = match get_exec(c, "arguments") {
        Some(x) => match arr_exec(x) {
            Some(xs) => xs,
            None => return None,
        },
        None => return None,
    };
    Some((name, args))
}

/// 段階の列の要素の名前の列。
fn phase_names_exec(ps: &Vec<Json>) -> (r: Vec<Vec<char>>)
    ensures
        strs(r@) == ps@.map_values(|p: Json| name_of(p)),
{
    let mut out: Vec<Vec<char>> = Vec::new();
    let mut i = 0;
    while i < ps.len()
        invariant
            i <= ps@.len(),
            strs(out@) =~= ps@.take(i as int).map_values(|p: Json| name_of(p)),
        decreases ps.len() - i,
    {
        let n = name_of_exec(&ps[i]);
        let ghost before = out@;
        out.push(n);
        proof {
            assert(ps@.take(i as int + 1) =~= ps@.take(i as int).push(ps@[i as int]));
            assert(strs(out@) =~= strs(before).push(name_of(ps@[i as int])));
        }
        i += 1;
    }
    proof {
        assert(ps@.take(ps@.len() as int) =~= ps@);
    }
    out
}

/// 接頭辞の付いた名前（[`qualified_name`] の実行版）。
fn qualified_name_exec(q: &Vec<char>, n: &Vec<char>) -> (r: Vec<char>)
    ensures
        r@ == qualified_name(q@, n@),
{
    proof {
        reveal_strlit(".");
    }
    let mut out = copy_chars(q);
    out.push('.');
    append(&mut out, n);
    proof {
        assert(out@ =~= q@ + "."@ + n@);
    }
    out
}

/// 受け手が `s.接頭辞` なら、接頭辞（[`qualifier_of`] の実行版）。
fn qualifier_of_exec<'a>(r: &'a Json, cx: &Cx<'a>) -> (res: Option<&'a Vec<char>>)
    ensures
        match res {
            Some(q) => qualifier_of(*r, actx(*cx)) == Some(q@),
            None => qualifier_of(*r, actx(*cx)) is None,
        },
{
    proof {
        reveal_strlit("call");
    }
    let (k, x) = match one_exec(r) {
        Some(kx) => kx,
        None => return None,
    };
    if !eqk(k, "call") {
        return None;
    }
    let (name, args) = match plain_parts(x) {
        Some(na) => na,
        None => return None,
    };
    if !is_on_state(x, cx) || args.len() != 0 {
        return None;
    }
    if index_of_exec(cx.states, name).is_some() || index_of_exec(cx.consts, name).is_some()
        || index_of_exec(cx.procs, name).is_some() || index_of_exec(cx.plocals, name).is_some() {
        return None;
    }
    Some(name)
}

/// 受け手が `s.移行` なら、移行の名前（[`migration_of`] の実行版）。
fn migration_of_exec<'a>(r: &'a Json, cx: &Cx<'a>) -> (res: Option<&'a Vec<char>>)
    ensures
        match res {
            Some(m) => migration_of(*r, actx(*cx)) == Some(m@),
            None => migration_of(*r, actx(*cx)) is None,
        },
{
    proof {
        reveal_strlit("call");
    }
    let (k, x) = match one_exec(r) {
        Some(kx) => kx,
        None => return None,
    };
    if !eqk(k, "call") {
        return None;
    }
    let (name, args) = match plain_parts(x) {
        Some(na) => na,
        None => return None,
    };
    if !is_on_state(x, cx) || args.len() != 0 || index_of_exec(cx.plocals, name).is_some() {
        return None;
    }
    if index_of_exec(&phase_names_exec(cx.phases), name).is_some() {
        Some(name)
    } else {
        None
    }
}

/// 移行の段階の列（[`phase_list`] の実行版）。
fn phase_list_exec<'a>(cx: &Cx<'a>, m: &Vec<char>) -> (r: Option<Vec<Vec<char>>>)
    ensures
        r matches Some(vs) ==> phase_list(actx(*cx), m@) == Some(strs(vs@)),
{
    proof {
        reveal_strlit("variants");
    }
    let i = match index_of_exec(&phase_names_exec(cx.phases), m) {
        Some(i) => i,
        None => return None,
    };
    if i >= cx.phases.len() {
        return None;
    }
    match get_exec(&cx.phases[i], "variants") {
        Some(v) => str_list_exec(v),
        None => None,
    }
}

/// 移行の段階の状態変数の名前（[`phase_name`] の実行版）。
fn phase_name_exec(m: &Vec<char>) -> (r: Vec<char>)
    ensures
        r@ == phase_name(m@),
{
    proof {
        reveal_strlit(".phase");
    }
    let mut out = copy_chars(m);
    out.push('.');
    out.push('p');
    out.push('h');
    out.push('a');
    out.push('s');
    out.push('e');
    proof {
        assert(out@ =~= m@ + ".phase"@);
    }
    out
}

/// IRの式 `y` が、段階の状態変数が段階 `l` に等しいことかを確かめる（[`phase_eq`]）。
fn is_phase_eq(y: &Json, i: usize, l: &Vec<char>) -> (r: bool)
    ensures
        r ==> phase_eq(*y, i as nat, l@),
{
    proof {
        reveal_strlit("eq");
    }
    match ir_op_exec(y, "eq") {
        Some(zs) => zs.len() == 2 && is_var(&zs[0], i) && is_variant(&zs[1], l),
        None => false,
    }
}

/// 移行の段階の参照が、IRの式 `e` を表すかを確かめる（[`phase_rel`]）。
fn check_phase<'a>(m: &Vec<char>, name: &Vec<char>, args: &Vec<Json>, e: &Json, cx: &Cx<'a>) -> (r: AstCheck)
    ensures
        r is Verified ==> phase_rel(m@, name@, args@, *e, actx(*cx)),
{
    proof {
        reveal_strlit("phase");
        reveal_strlit("during");
        reveal_strlit("reached");
        reveal_strlit("any");
    }
    let vs = match phase_list_exec(cx, m) {
        Some(vs) => vs,
        None => return AstCheck::Mismatch,
    };
    let i = match index_of_exec(cx.states, &phase_name_exec(m)) {
        Some(i) => i,
        None => return AstCheck::Mismatch,
    };
    if eqk(name, "phase") {
        return if args.len() == 0 && is_var(e, i) {
            AstCheck::Verified
        } else {
            AstCheck::Mismatch
        };
    }
    if eqk(name, "during") {
        if args.len() == 0 {
            return AstCheck::Unsupported;
        }
        let ys = match ir_op_exec(e, "any") {
            Some(ys) => ys,
            None => return AstCheck::Mismatch,
        };
        if ys.len() != args.len() {
            return AstCheck::Mismatch;
        }
        let mut k = 0;
        while k < args.len()
            invariant
                k <= args@.len(),
                ys@.len() == args@.len(),
                phase_list(actx(*cx), m@) == Some(strs(vs@)),
                forall|q: int|
                    0 <= q < k ==> (symbol_of(#[trigger] args@[q]) matches Some(l) && index_of(strs(vs@), l) is Some
                        && phase_eq(ys@[q], i as nat, l)),
            decreases args.len() - k,
        {
            let l = match symbol_of_exec(&args[k]) {
                Some(l) => l,
                None => return AstCheck::Unsupported,
            };
            if index_of_exec(&vs, l).is_none() {
                return AstCheck::Mismatch;
            }
            if !is_phase_eq(&ys[k], i, l) {
                return AstCheck::Mismatch;
            }
            k += 1;
        }
        return AstCheck::Verified;
    }
    if eqk(name, "reached") {
        if args.len() != 1 {
            return AstCheck::Unsupported;
        }
        let p = match symbol_of_exec(&args[0]) {
            Some(p) => p,
            None => return AstCheck::Unsupported,
        };
        let j = match index_of_exec(&vs, p) {
            Some(j) => j,
            None => return AstCheck::Mismatch,
        };
        let ys = match ir_op_exec(e, "any") {
            Some(ys) => ys,
            None => return AstCheck::Mismatch,
        };
        if j >= vs.len() || ys.len() != vs.len() - j {
            return AstCheck::Mismatch;
        }
        let mut t = j;
        while t < vs.len()
            invariant
                j <= t <= vs@.len(),
                ys@.len() == vs@.len() - j,
                forall|q: int| 0 <= q < t - j ==> phase_eq(#[trigger] ys@[q], i as nat, strs(vs@)[j + q]),
            decreases vs.len() - t,
        {
            if !is_phase_eq(&ys[t - j], i, &vs[t]) {
                return AstCheck::Mismatch;
            }
            proof {
                assert(strs(vs@)[j + (t - j) as int] == vs@[t as int]@);
            }
            t += 1;
        }
        return AstCheck::Verified;
    }
    AstCheck::Unsupported
}

/// 受け手が `s.プロセス` なら、プロセスの名前とインスタンスの数（[`process_of`] の実行版）。
fn process_of_exec<'a>(r: &'a Json, cx: &Cx<'a>) -> (res: Option<(&'a Vec<char>, usize)>)
    ensures
        match res {
            Some((pn, n)) => process_of(*r, actx(*cx)) == Some((pn@, n as nat)),
            None => process_of(*r, actx(*cx)) is None,
        },
{
    proof {
        reveal_strlit("call");
    }
    let (k, x) = match one_exec(r) {
        Some(kx) => kx,
        None => return None,
    };
    if !eqk(k, "call") {
        return None;
    }
    let (name, args) = match plain_parts(x) {
        Some(na) => na,
        None => return None,
    };
    if !is_on_state(x, cx) || args.len() != 0 {
        return None;
    }
    match proc_count_exec(cx, name) {
        Some(n) => Some((name, n)),
        None => None,
    }
}

/// インスタンスの番号の位置の構文木が表す整数（[`instance_number`] の実行版）。
fn instance_number_exec<'a>(a: &'a Json, cx: &Cx<'a>) -> (r: Option<i128>)
    ensures
        match r {
            Some(m) => instance_number(*a, actx(*cx)) == Some(m as int),
            None => instance_number(*a, actx(*cx)) is None,
        },
{
    proof {
        reveal_strlit("local");
        reveal_strlit("constant");
        reveal_strlit("value");
        reveal_strlit("built");
    }
    if let Some(n) = integer_of_exec(a) {
        return Some(n as i128);
    }
    let (k, x) = match one_exec(a) {
        Some(kx) => kx,
        None => return None,
    };
    if eqk(k, "built") {
        return match integer_of_exec(x) {
            Some(n) => Some(n as i128),
            None => None,
        };
    }
    let constant = eqk(k, "constant");
    if !eqk(k, "local") && !constant {
        return None;
    }
    let w = match str_exec(x) {
        Some(w) => w,
        None => return None,
    };
    if !constant && (lookup_exec(cx, w).is_some() || index_of_exec(cx.params, w).is_some() || index_of_exec(cx.locals, w).is_some()
        || chars_eq(w, cx.p)) {
        return None;
    }
    if !constant && cx.pparam.len() > 0 && chars_eq(w, cx.pparam) {
        return Some(cx.pid as i128);
    }
    let vi = match index_of_exec(cx.vnames, w) {
        Some(vi) => vi,
        None => return None,
    };
    if vi >= cx.vals.len() {
        return None;
    }
    match get_exec(&cx.vals[vi], "value") {
        Some(v) => match integer_of_exec(v) {
            Some(n) => Some(n as i128),
            None => None,
        },
        None => None,
    }
}

/// 受け手が指すインスタンス（[`instance_of`] の実行版）。
fn instance_of_exec<'a>(r: &'a Json, cx: &Cx<'a>) -> (res: Option<(&'a Vec<char>, usize)>)
    ensures
        match res {
            Some((pn, id)) => instance_of(*r, actx(*cx)) == Some((pn@, id as nat)),
            None => instance_of(*r, actx(*cx)) is None,
        },
{
    proof {
        reveal_strlit("local");
        reveal_strlit("call");
        reveal_strlit("[]");
        reveal_strlit("receiver");
    }
    let (k, x) = match one_exec(r) {
        Some(kx) => kx,
        None => return None,
    };
    if eqk(k, "local") {
        return match str_exec(x) {
            Some(w) => match lookup_exec(cx, w) {
                Some(bd) => if bd.number || bd.quant {
                    None
                } else {
                    Some((bd.process, bd.id))
                },
                None => None,
            },
            None => None,
        };
    }
    if !eqk(k, "call") {
        return None;
    }
    let (name, args) = match plain_parts(x) {
        Some(na) => na,
        None => return None,
    };
    if !eqk(name, "[]") || args.len() != 1 {
        return None;
    }
    let rc = match get_exec(x, "receiver") {
        Some(rc) => rc,
        None => return None,
    };
    match (instance_number_exec(&args[0], cx), process_of_exec(rc, cx)) {
        (Some(n), Some((pn, count))) => if 0 <= n && n < (count as i128) {
            Some((pn, n as usize))
        } else {
            None
        },
        _ => None,
    }
}

/// インスタンスの状態の参照が、IRの式 `e` を表すかを確かめる（[`member_rel`]）。
fn check_member<'a>(pn: &Vec<char>, id: usize, name: &Vec<char>, e: &Json, cx: &Cx<'a>) -> (r: AstCheck)
    ensures
        r is Verified ==> member_rel(pn@, id as nat, name@, *e, actx(*cx)),
{
    proof {
        reveal_strlit("done");
        reveal_strlit("crashed");
        reveal_strlit("eq");
        reveal_strlit("enum");
        reveal_strlit("type");
        reveal_strlit("variant");
    }
    if eqk(name, "done") || eqk(name, "crashed") {
        let ys = match ir_op_exec(e, "eq") {
            Some(ys) => ys,
            None => return AstCheck::Mismatch,
        };
        if ys.len() != 2 {
            return AstCheck::Mismatch;
        }
        let i = match index_of_exec(cx.states, &inst_name_exec(pn, id, &pc_chars())) {
            Some(i) => i,
            None => return AstCheck::Mismatch,
        };
        if !is_var(&ys[0], i) {
            return AstCheck::Mismatch;
        }
        let (key, o) = match one_exec(&ys[1]) {
            Some(x) => x,
            None => return AstCheck::Mismatch,
        };
        if !eqk(key, "enum") {
            return AstCheck::Mismatch;
        }
        match get_exec(o, "type") {
            Some(t) => if str_exec(t).is_none() {
                return AstCheck::Mismatch;
            },
            None => return AstCheck::Mismatch,
        }
        match get_exec(o, "variant") {
            Some(v) => match str_exec(v) {
                Some(x) => if chars_eq(x, name) {
                    AstCheck::Verified
                } else {
                    AstCheck::Mismatch
                },
                None => AstCheck::Mismatch,
            },
            None => AstCheck::Mismatch,
        }
    } else {
        match index_of_exec(cx.states, &inst_name_exec(pn, id, name)) {
            Some(i) => if is_var(e, i) {
                AstCheck::Verified
            } else {
                AstCheck::Mismatch
            },
            None => AstCheck::Unsupported,
        }
    }
}

pub open spec fn derefs(v: Seq<&Json>) -> Seq<Json> {
    v.map_values(|r: &Json| *r)
}

/// `count` の項（[`count_terms`] の実行版）。
fn count_terms_exec<'b>(e: &'b Json, n: usize) -> (r: Option<Vec<&'b Json>>)
    ensures
        r matches Some(v) ==> count_terms(*e, n as nat) == Some(derefs(v@)),
    decreases n,
{
    proof {
        reveal_strlit("add");
    }
    if n == 0 {
        None
    } else if n == 1 {
        let mut v = Vec::new();
        v.push(e);
        proof {
            assert(derefs(v@) =~= seq![*e]);
        }
        Some(v)
    } else {
        let ys = match ir_op_exec(e, "add") {
            Some(ys) => ys,
            None => return None,
        };
        if ys.len() != 2 {
            return None;
        }
        match count_terms_exec(&ys[0], n - 1) {
            Some(mut ts) => {
                let ghost before = ts@;
                ts.push(&ys[1]);
                proof {
                    assert(derefs(ts@) =~= derefs(before).push(ys@[1]));
                }
                Some(ts)
            },
            None => None,
        }
    }
}

/// インスタンスの数だけ並んだ項（[`iter_terms`] の実行版）。
fn iter_terms_exec<'b>(name: &Vec<char>, e: &'b Json, n: usize) -> (r: Option<Vec<&'b Json>>)
    ensures
        r matches Some(v) ==> iter_terms(name@, *e, n as nat) == Some(derefs(v@)),
{
    proof {
        reveal_strlit("all?");
        reveal_strlit("any?");
        reveal_strlit("count");
        reveal_strlit("all");
        reveal_strlit("any");
    }
    if eqk(name, "count") {
        return count_terms_exec(e, n);
    }
    let ys = if eqk(name, "all?") {
        ir_op_exec(e, "all")
    } else if eqk(name, "any?") {
        ir_op_exec(e, "any")
    } else {
        None
    };
    let ys = match ys {
        Some(ys) => ys,
        None => return None,
    };
    let mut out: Vec<&'b Json> = Vec::new();
    let mut i = 0;
    while i < ys.len()
        invariant
            i <= ys@.len(),
            derefs(out@) =~= ys@.subrange(0, i as int),
        decreases ys.len() - i,
    {
        let ghost before = out@;
        out.push(&ys[i]);
        proof {
            assert(derefs(out@) =~= derefs(before).push(ys@[i as int]));
            assert(ys@.subrange(0, i as int + 1) =~= ys@.subrange(0, i as int).push(ys@[i as int]));
        }
        i += 1;
    }
    proof {
        assert(ys@.subrange(0, ys@.len() as int) =~= ys@);
    }
    Some(out)
}

/// 項から本体に対応する式を取り出す（[`term_body`] の実行版）。
fn term_body_exec<'b>(name: &Vec<char>, t: &'b Json) -> (r: Option<&'b Json>)
    ensures
        r matches Some(c) ==> term_body(name@, *t) == Some(*c),
{
    proof {
        reveal_strlit("count");
        reveal_strlit("ite");
        reveal_strlit("int");
    }
    if !eqk(name, "count") {
        return Some(t);
    }
    let ys = match ir_op_exec(t, "ite") {
        Some(ys) => ys,
        None => return None,
    };
    if ys.len() != 3 {
        return None;
    }
    let one_ok = match one_exec(&ys[1]) {
        Some((k, Json::Int(m))) => eqk(k, "int") && *m == 1,
        _ => false,
    };
    let zero_ok = match one_exec(&ys[2]) {
        Some((k, Json::Int(m))) => eqk(k, "int") && *m == 0,
        _ => false,
    };
    if one_ok && zero_ok {
        Some(&ys[0])
    } else {
        None
    }
}

pub open spec fn opt_view(o: Option<&Vec<char>>) -> Option<Seq<char>> {
    match o {
        Some(i) => Some(i@),
        None => None,
    }
}

/// インスタンスをたどるブロックの引数と本体（[`iter_block`] の実行版）。
fn iter_block_exec<'b>(blk: &'b Json) -> (r: Option<(&'b Vec<char>, Option<&'b Vec<char>>, &'b Json)>)
    ensures
        r matches Some((w, num, body)) ==> iter_block(*blk) == Some((w@, opt_view(num), *body)),
{
    proof {
        reveal_strlit("block");
        reveal_strlit("parameters");
        reveal_strlit("body");
    }
    let (k, bb) = match one_exec(blk) {
        Some(x) => x,
        None => return None,
    };
    if !eqk(k, "block") {
        return None;
    }
    let ps = match get_exec(bb, "parameters") {
        Some(x) => match arr_exec(x) {
            Some(ps) => ps,
            None => return None,
        },
        None => return None,
    };
    let xs = match get_exec(bb, "body") {
        Some(x) => match arr_exec(x) {
            Some(xs) => xs,
            None => return None,
        },
        None => return None,
    };
    if xs.len() != 1 {
        return None;
    }
    if ps.len() == 1 {
        match str_exec(&ps[0]) {
            Some(w) => Some((w, None, &xs[0])),
            None => None,
        }
    } else if ps.len() == 2 {
        match (str_exec(&ps[0]), str_exec(&ps[1])) {
            (Some(w), Some(i)) => Some((w, Some(i), &xs[0])),
            _ => None,
        }
    } else {
        None
    }
}

/// 式 `e` から、2要素の `all` の1つ目を `n` 回たどった式（[`conj_left`] の実行版）。
fn conj_left_exec<'a>(e: &'a Json, n: usize) -> (r: Option<&'a Json>)
    ensures
        match r {
            Some(x) => conj_left(*e, n as nat) == Some(*x),
            None => conj_left(*e, n as nat) is None,
        },
    decreases n,
{
    proof {
        reveal_strlit("all");
    }
    if n == 0 {
        return Some(e);
    }
    match ir_op_exec(e, "all") {
        Some(ys) => if ys.len() == 2 {
            conj_left_exec(&ys[0], n - 1)
        } else {
            None
        },
        None => None,
    }
}

/// 有界応答性のモニタの初期条件の、応答とトリガーの式（[`monitor_parts`] の実行版）。
fn monitor_parts_exec<'a>(c: &'a Json, name: &Vec<char>, states: &Vec<Vec<char>>) -> (r: Option<(&'a Json, &'a Json)>)
    ensures
        r matches Some((x, y)) ==> monitor_parts(*c, name@, strs(states@)) == Some((*x, *y)),
{
    proof {
        reveal_strlit("eq");
        reveal_strlit("var");
        reveal_strlit("ite");
        reveal_strlit(".elapsed");
    }
    let ys = match ir_op_exec(c, "eq") {
        Some(ys) => ys,
        None => return None,
    };
    let mut target = copy_chars(name);
    target.push('.');
    target.push('e');
    target.push('l');
    target.push('a');
    target.push('p');
    target.push('s');
    target.push('e');
    target.push('d');
    proof {
        assert(target@ =~= name@ + ".elapsed"@);
    }
    let k = match index_of_exec(states, &target) {
        Some(k) => k,
        None => return None,
    };
    if ys.len() != 2 || !is_index_ref(&ys[0], "var", k) {
        return None;
    }
    let xs = match ir_op_exec(&ys[1], "ite") {
        Some(xs) => xs,
        None => return None,
    };
    if xs.len() != 3 {
        return None;
    }
    let zs = match ir_op_exec(&xs[2], "ite") {
        Some(zs) => zs,
        None => return None,
    };
    if zs.len() != 3 {
        return None;
    }
    Some((&xs[0], &zs[0]))
}

/// 有界応答性の記録の、モニタの初期条件（[`monitor_init`] の実行版）。`initial` はIRの初期条件。
fn monitor_init_exec<'a>(d: &Json, initial: Option<&'a Json>, Ghost(ir): Ghost<Json>) -> (r: Option<&'a Json>)
    requires
        match initial {
            Some(t) => !absent(ir, "initial_constraint"@) && at(ir, "initial_constraint"@) == *t,
            None => absent(ir, "initial_constraint"@),
        },
    ensures
        r matches Some(c) ==> monitor_init(*d, ir) == Some(*c),
{
    proof {
        reveal_strlit("depth");
        reveal_strlit("leaf");
        reveal_strlit("all");
    }
    let t = match initial {
        Some(t) => t,
        None => return None,
    };
    let n: usize = match get_exec(d, "depth") {
        Some(Json::Int(m)) => if 0 <= *m && *m <= 1000000 {
            *m as usize
        } else {
            return None;
        },
        _ => return None,
    };
    let leaf = match get_exec(d, "leaf") {
        Some(Json::Bool(b)) => *b,
        _ => return None,
    };
    let x = match conj_left_exec(t, n) {
        Some(x) => x,
        None => return None,
    };
    if leaf {
        return Some(x);
    }
    match ir_op_exec(x, "all") {
        Some(ys) => if ys.len() == 2 {
            Some(&ys[1])
        } else {
            None
        },
        None => None,
    }
}

/// オブジェクトのキー `k` の値が配列なら、その配列（[`ir_op`] の実行版）。
fn ir_op_exec<'a>(e: &'a Json, k: &str) -> (r: Option<&'a Vec<Json>>)
    requires
        k.is_ascii(),
    ensures
        match r {
            Some(ys) => ir_op(*e, k@) == Some(ys@),
            None => ir_op(*e, k@) is None,
        },
{
    match one_exec(e) {
        Some((key, b)) => if eqk(key, k) {
            arr_exec(b)
        } else {
            None
        },
        None => None,
    }
}

/// 2項の演算子のIRのキー（[`binary_key`] の実行版）。
fn binary_key_exec(name: &Vec<char>) -> (r: Option<&'static str>)
    ensures
        match r {
            Some(k) => k.is_ascii() && binary_key(name@) == Some(k@),
            None => binary_key(name@) is None,
        },
{
    proof {
        reveal_strlit("+");
        reveal_strlit("-");
        reveal_strlit("*");
        reveal_strlit("/");
        reveal_strlit("%");
        reveal_strlit("<");
        reveal_strlit("<=");
        reveal_strlit(">");
        reveal_strlit(">=");
        reveal_strlit("==");
        reveal_strlit("!=");
        reveal_strlit("add");
        reveal_strlit("sub");
        reveal_strlit("mul");
        reveal_strlit("div");
        reveal_strlit("mod");
        reveal_strlit("lt");
        reveal_strlit("le");
        reveal_strlit("gt");
        reveal_strlit("ge");
        reveal_strlit("eq");
        reveal_strlit("ne");
    }
    if eqk(name, "+") {
        Some("add")
    } else if eqk(name, "-") {
        Some("sub")
    } else if eqk(name, "*") {
        Some("mul")
    } else if eqk(name, "/") {
        Some("div")
    } else if eqk(name, "%") {
        Some("mod")
    } else if eqk(name, "<") {
        Some("lt")
    } else if eqk(name, "<=") {
        Some("le")
    } else if eqk(name, ">") {
        Some("gt")
    } else if eqk(name, ">=") {
        Some("ge")
    } else if eqk(name, "==") {
        Some("eq")
    } else if eqk(name, "!=") {
        Some("ne")
    } else {
        None
    }
}

/// 1項の演算子と述語のIRのキー（[`unary_key`] の実行版）。
fn unary_key_exec(name: &Vec<char>) -> (r: Option<&'static str>)
    ensures
        match r {
            Some(k) => k.is_ascii() && unary_key(name@) == Some(k@),
            None => unary_key(name@) is None,
        },
{
    proof {
        reveal_strlit("!");
        reveal_strlit("some?");
        reveal_strlit("none?");
        reveal_strlit("empty?");
        reveal_strlit("not");
        reveal_strlit("is_some");
        reveal_strlit("is_none");
        reveal_strlit("is_empty");
        reveal_strlit("size");
        reveal_strlit("first");
        reveal_strlit("last");
        reveal_strlit("pop");
        reveal_strlit("shift");
        reveal_strlit("unwrap");
        reveal_strlit("keys");
    }
    if eqk(name, "!") {
        Some("not")
    } else if eqk(name, "some?") {
        Some("is_some")
    } else if eqk(name, "none?") {
        Some("is_none")
    } else if eqk(name, "empty?") {
        Some("is_empty")
    } else if eqk(name, "size") {
        Some("size")
    } else if eqk(name, "first") {
        Some("first")
    } else if eqk(name, "last") {
        Some("last")
    } else if eqk(name, "pop") {
        Some("pop")
    } else if eqk(name, "shift") {
        Some("shift")
    } else if eqk(name, "unwrap") {
        Some("unwrap")
    } else if eqk(name, "keys") {
        Some("keys")
    } else {
        None
    }
}

/// 引数を取る複合型のメソッドのIRのキーと引数の数（[`method_key`] の実行版）。
fn method_key_exec(name: &Vec<char>) -> (r: Option<(&'static str, usize)>)
    ensures
        match r {
            Some((k, n)) => k.is_ascii() && method_key(name@) == Some((k@, n as nat)),
            None => method_key(name@) is None,
        },
{
    proof {
        reveal_strlit("add");
        reveal_strlit("insert");
        reveal_strlit("push");
        reveal_strlit("key?");
        reveal_strlit("has_key");
        reveal_strlit("union");
        reveal_strlit("intersection");
        reveal_strlit("difference");
        reveal_strlit("subset?");
        reveal_strlit("subset");
        reveal_strlit("put");
    }
    if eqk(name, "add") {
        Some(("insert", 1))
    } else if eqk(name, "push") {
        Some(("push", 1))
    } else if eqk(name, "key?") {
        Some(("has_key", 1))
    } else if eqk(name, "union") {
        Some(("union", 1))
    } else if eqk(name, "intersection") {
        Some(("intersection", 1))
    } else if eqk(name, "difference") {
        Some(("difference", 1))
    } else if eqk(name, "subset?") {
        Some(("subset", 1))
    } else if eqk(name, "put") {
        Some(("put", 2))
    } else {
        None
    }
}

/// `min` と `max` の比較のIRのキー（[`minmax_key`] の実行版）。
fn minmax_key_exec(name: &Vec<char>) -> (r: Option<&'static str>)
    ensures
        match r {
            Some(k) => k.is_ascii() && minmax_key(name@) == Some(k@),
            None => minmax_key(name@) is None,
        },
{
    proof {
        reveal_strlit("min");
        reveal_strlit("max");
        reveal_strlit("le");
        reveal_strlit("ge");
    }
    if eqk(name, "min") {
        Some("le")
    } else if eqk(name, "max") {
        Some("ge")
    } else {
        None
    }
}

/// n項の論理演算のIRのキー（[`nary_key`] の実行版）。
fn nary_key_exec(name: &Vec<char>) -> (r: Option<&'static str>)
    ensures
        match r {
            Some(k) => k.is_ascii() && nary_key(name@) == Some(k@),
            None => nary_key(name@) is None,
        },
{
    proof {
        reveal_strlit("all");
        reveal_strlit("any");
    }
    if eqk(name, "all") {
        Some("all")
    } else if eqk(name, "any") {
        Some("any")
    } else {
        None
    }
}

/// 関数のIRのキーと引数の数（[`function_key`] の実行版）。
fn function_key_exec(name: &Vec<char>) -> (r: Option<(&'static str, usize)>)
    ensures
        match r {
            Some((k, n)) => k.is_ascii() && function_key(name@) == Some((k@, n as nat)),
            None => function_key(name@) is None,
        },
{
    proof {
        reveal_strlit("implies");
        reveal_strlit("some");
    }
    if eqk(name, "implies") {
        Some(("implies", 2))
    } else if eqk(name, "some") {
        Some(("some", 1))
    } else {
        None
    }
}

fn symbol_of_exec(a: &Json) -> (r: Option<&Vec<char>>)
    ensures
        match r {
            Some(l) => symbol_of(*a) == Some(l@),
            None => symbol_of(*a) is None,
        },
{
    proof {
        reveal_strlit("symbol");
    }
    match one_exec(a) {
        Some((k, x)) => if eqk(k, "symbol") {
            str_exec(x)
        } else {
            None
        },
        None => None,
    }
}

fn integer_of_exec(a: &Json) -> (r: Option<i64>)
    ensures
        r == integer_of(*a),
{
    proof {
        reveal_strlit("integer");
    }
    match one_exec(a) {
        Some((k, Json::Int(n))) => if eqk(k, "integer") {
            Some(*n)
        } else {
            None
        },
        _ => None,
    }
}

/// 構文木の式 `a` が、IRの式 `e` を表すかを確かめる。
fn check_ast<'a>(a: &'a Json, e: &'a Json, cx: &Cx<'a>) -> (r: AstCheck)
    ensures
        r is Verified ==> ast_rel(*a, *e, actx(*cx)),
    decreases a, 5nat,
{
    let (k, b) = match one_exec(a) {
        Some(x) => x,
        None => return AstCheck::Unsupported,
    };
    proof {
        lemma_one_dec(*a);
    }
    check_node(k, b, e, cx)
}

/// リテラルの節点が、IRの式 `e` を表すかを確かめる（[`lit_rel`]）。
fn check_lit(k: &Vec<char>, b: &Json, e: &Json) -> (r: AstCheck)
    ensures
        r is Verified ==> lit_rel(k@, *b, *e),
{
    proof {
        reveal_strlit("integer");
        reveal_strlit("int");
        reveal_strlit("true");
        reveal_strlit("false");
        reveal_strlit("bool");
        reveal_strlit("symbol");
        reveal_strlit("enum");
        reveal_strlit("type");
        reveal_strlit("variant");
    }
    if eqk(k, "integer") {
        let n = match b {
            Json::Int(n) => *n,
            _ => return AstCheck::Unsupported,
        };
        match one_exec(e) {
            Some((key, x)) => match x {
                Json::Int(m) => if eqk(key, "int") && *m == n {
                    AstCheck::Verified
                } else {
                    AstCheck::Mismatch
                },
                _ => AstCheck::Mismatch,
            },
            None => AstCheck::Mismatch,
        }
    } else if eqk(k, "true") || eqk(k, "false") {
        let want = eqk(k, "true");
        match one_exec(e) {
            Some((key, x)) => match x {
                Json::Bool(v) => if eqk(key, "bool") && *v == want {
                    AstCheck::Verified
                } else {
                    AstCheck::Mismatch
                },
                _ => AstCheck::Mismatch,
            },
            None => AstCheck::Mismatch,
        }
    } else if eqk(k, "symbol") {
        let l = match str_exec(b) {
            Some(l) => l,
            None => return AstCheck::Unsupported,
        };
        let (key, o) = match one_exec(e) {
            Some(x) => x,
            None => return AstCheck::Mismatch,
        };
        if !eqk(key, "enum") {
            return AstCheck::Mismatch;
        }
        match get_exec(o, "type") {
            Some(t) => if str_exec(t).is_none() {
                return AstCheck::Mismatch;
            },
            None => return AstCheck::Mismatch,
        }
        match get_exec(o, "variant") {
            Some(v) => match str_exec(v) {
                Some(x) => if chars_eq(x, l) {
                    AstCheck::Verified
                } else {
                    AstCheck::Mismatch
                },
                None => AstCheck::Mismatch,
            },
            None => AstCheck::Mismatch,
        }
    } else {
        AstCheck::Unsupported
    }
}

/// 構文木の節点が、IRの式 `e` を表すかを確かめる（[`node_rel`]）。
fn check_node<'a>(k: &Vec<char>, b: &'a Json, e: &'a Json, cx: &Cx<'a>) -> (r:
    AstCheck)
    ensures
        r is Verified ==> node_rel(k@, *b, *e, actx(*cx)),
    decreases b, 4nat,
{
    proof {
        lemma_arr_dec(*b);
        reveal_strlit("integer");
        reveal_strlit("int");
        reveal_strlit("true");
        reveal_strlit("false");
        reveal_strlit("bool");
        reveal_strlit("symbol");
        reveal_strlit("enum");
        reveal_strlit("type");
        reveal_strlit("variant");
        reveal_strlit("array");
        reveal_strlit("tuple");
        reveal_strlit("hash");
        reveal_strlit("nil");
        reveal_strlit("none");
        reveal_strlit("constant");
        reveal_strlit("parentheses");
        reveal_strlit("and");
        reveal_strlit("or");
        reveal_strlit("call");
        reveal_strlit("all");
        reveal_strlit("any");
        reveal_strlit("local");
        reveal_strlit("built");
        reveal_strlit("if");
        reveal_strlit("ite");
    }
    if is_lit_kind(k) {
        check_lit(k, b, e)
    } else if eqk(k, "array") {
        match ir_op_exec(e, "tuple") {
            Some(ys) => {
                let r = check_list(b, ys, 0, cx);
                proof {
                    assert(ys@.skip(0) =~= ys@);
                }
                r
            },
            None => check_list_value(b, e, cx),
        }
    } else if eqk(k, "if") {
        match ir_op_exec(e, "ite") {
            Some(ys) => if ys.len() == 3 {
                let r = check_list(b, ys, 0, cx);
                proof {
                    assert(ys@.skip(0) =~= ys@);
                }
                r
            } else {
                AstCheck::Mismatch
            },
            None => AstCheck::Mismatch,
        }
    } else if eqk(k, "constant") {
        match str_exec(b) {
            Some(w) => check_built(w, e, cx),
            None => AstCheck::Unsupported,
        }
    } else if eqk(k, "nil") {
        match one_exec(e) {
            Some((key, _)) => if eqk(key, "none") {
                AstCheck::Verified
            } else {
                AstCheck::Mismatch
            },
            None => AstCheck::Mismatch,
        }
    } else if eqk(k, "hash") {
        if is_map_value(e) {
            check_map(b, e, cx)
        } else {
            check_record(b, e, cx)
        }
    } else if eqk(k, "parentheses") {
        match arr_exec(b) {
            Some(xs) => if xs.len() == 1 {
                check_ast(&xs[0], e, cx)
            } else {
                AstCheck::Unsupported
            },
            None => AstCheck::Unsupported,
        }
    } else if eqk(k, "and") {
        check_pair(b, e, "all", cx)
    } else if eqk(k, "or") {
        check_pair(b, e, "any", cx)
    } else if eqk(k, "call") {
        check_call(b, e, cx)
    } else if eqk(k, "built") {
        match one_exec(b) {
            Some((k2, b2)) => check_built_value(k2, b2, e),
            None => AstCheck::Mismatch,
        }
    } else if eqk(k, "local") {
        let w = match str_exec(b) {
            Some(w) => w,
            None => return AstCheck::Unsupported,
        };
        let bd = match lookup_exec(cx, w) {
            Some(bd) => bd,
            None => return check_post(w, e, cx),
        };
        let (key, x) = match one_exec(e) {
            Some(kx) => kx,
            None => return AstCheck::Mismatch,
        };
        if bd.quant {
            let same = eqk(key, "local") && match (str_exec(x), bd.ir) {
                (Some(n), Some(ir)) => chars_eq(n, ir),
                _ => false,
            };
            return if same {
                AstCheck::Verified
            } else {
                AstCheck::Mismatch
            };
        }
        if !bd.number {
            return AstCheck::Unsupported;
        }
        match x {
            Json::Int(m) => if eqk(key, "int") && *m >= 0 && (*m as i128) == (bd.id as i128) {
                AstCheck::Verified
            } else {
                AstCheck::Mismatch
            },
            _ => AstCheck::Mismatch,
        }
    } else {
        AstCheck::Unsupported
    }
}

/// IRの Record のフィールドの名前（[`field_name`]）。
fn field_name_exec(f: &Json) -> (r: Option<&Vec<char>>)
    ensures
        match r {
            Some(n) => field_name(*f) == Some(n@),
            None => field_name(*f) is None,
        },
{
    proof {
        reveal_strlit("name");
    }
    match get_exec(f, "name") {
        Some(n) => str_exec(n),
        None => None,
    }
}

/// Hash の組のキー（[`pair_key`]）。
fn pair_key_exec(p: &Json) -> (r: Option<&Vec<char>>)
    ensures
        match r {
            Some(l) => pair_key(*p) == Some(l@),
            None => pair_key(*p) is None,
        },
{
    match arr_exec(p) {
        Some(kv) => if kv.len() == 2 {
            symbol_of_exec(&kv[0])
        } else {
            None
        },
        None => None,
    }
}

/// キーが `l` の最初の組の位置（[`key_index`]）。
fn key_index_exec(ps: &Vec<Json>, l: &Vec<char>) -> (r: Option<usize>)
    ensures
        match r {
            Some(j) => key_index(ps@, l@, 0) == Some(j as nat) && j < ps@.len(),
            None => key_index(ps@, l@, 0) is None,
        },
{
    let mut j = 0;
    while j < ps.len()
        invariant
            j <= ps@.len(),
            key_index(ps@, l@, 0) == key_index(ps@, l@, j as nat),
        decreases ps.len() - j,
    {
        let same = match pair_key_exec(&ps[j]) {
            Some(k) => chars_eq(k, l),
            None => false,
        };
        if same {
            return Some(j);
        }
        j += 1;
    }
    None
}

/// IRの Record のフィールド `fs[i]` の名前が、それより前のフィールドの名前と重ならなければ、キーがその名前の
/// 最初の Hash の組の位置（[`key_index`]）。
fn field_pair(ps: &Vec<Json>, fs: &Vec<Json>, i: usize) -> (r: Option<usize>)
    requires
        i < fs@.len(),
    ensures
        r matches Some(j) ==> (field_name(fs@[i as int]) matches Some(l) && key_index(ps@, l, 0) == Some(j as nat)
            && j < ps@.len()) && forall|t: int| 0 <= t < i ==> field_name(#[trigger] fs@[t]) != field_name(fs@[i as int]),
{
    let name = match field_name_exec(&fs[i]) {
        Some(n) => n,
        None => return None,
    };
    let mut q = 0;
    while q < i
        invariant
            q <= i,
            i < fs@.len(),
            field_name(fs@[i as int]) == Some(name@),
            forall|t: int| 0 <= t < q ==> field_name(#[trigger] fs@[t]) != field_name(fs@[i as int]),
        decreases i - q,
    {
        match field_name_exec(&fs[q]) {
            Some(m) => if chars_eq(m, name) {
                return None;
            },
            None => {},
        }
        q += 1;
    }
    key_index_exec(ps, name)
}

/// Hash の値が、IRの Record の値 `e` を表すかを確かめる（[`record_rel`]）。
fn check_record<'a>(b: &'a Json, e: &'a Json, cx: &Cx<'a>) -> (r: AstCheck)
    ensures
        r is Verified ==> record_rel(*b, *e, actx(*cx)),
    decreases b, 3nat,
{
    proof {
        lemma_arr_dec(*b);
        reveal_strlit("record");
    }
    let ps = match arr_exec(b) {
        Some(ps) => ps,
        None => return AstCheck::Unsupported,
    };
    let (k, f) = match one_exec(e) {
        Some(x) => x,
        None => return AstCheck::Mismatch,
    };
    if !eqk(k, "record") {
        return AstCheck::Mismatch;
    }
    let fs = match arr_exec(f) {
        Some(fs) => fs,
        None => return AstCheck::Mismatch,
    };
    if fs.len() != ps.len() {
        return AstCheck::Mismatch;
    }
    let mut i = 0;
    while i < fs.len()
        invariant
            i <= fs@.len(),
            fs@.len() == ps@.len(),
            arr(*b) == Some(ps@),
            one(*e) == Some((k@, *f)),
            k@ == "record"@,
            arr(*f) == Some(fs@),
            forall|q: int| 0 <= q < ps@.len() ==> decreases_to!(*b => #[trigger] ps@[q]),
            forall|q: int, t: int| 0 <= q < t < i ==> #[trigger] field_name(fs@[q]) != #[trigger] field_name(fs@[t]),
            forall|q: int|
                0 <= q < i ==> (#[trigger] field_name(fs@[q]) matches Some(l) && (key_index(ps@, l, 0) matches Some(j)
                    && j < ps@.len() && assoc_rel(ps@[j as int], fs@[q], actx(*cx)))),
        decreases fs.len() - i,
    {
        let j = match field_pair(ps, fs, i) {
            Some(j) => j,
            None => return AstCheck::Mismatch,
        };
        match check_assoc(&ps[j], &fs[i], cx) {
            AstCheck::Verified => {},
            other => return other,
        }
        proof {
            assert forall|q: int, t: int| 0 <= q < t < i + 1 implies #[trigger] field_name(fs@[q]) != #[trigger] field_name(
                fs@[t],
            ) by {
                if t == i {
                    assert(field_name(fs@[q]) != field_name(fs@[i as int]));
                }
            }
        }
        i += 1;
    }
    AstCheck::Verified
}

/// Hash の組の値が、IRの Record のフィールド `f` の `expr` を表すかを確かめる（[`assoc_rel`]）。
fn check_assoc<'a>(p: &'a Json, f: &'a Json, cx: &Cx<'a>) -> (r: AstCheck)
    ensures
        r is Verified ==> assoc_rel(*p, *f, actx(*cx)),
    decreases p, 2nat,
{
    proof {
        lemma_arr_dec(*p);
        reveal_strlit("expr");
    }
    let kv = match arr_exec(p) {
        Some(kv) => kv,
        None => return AstCheck::Unsupported,
    };
    if kv.len() != 2 {
        return AstCheck::Unsupported;
    }
    match get_exec(f, "expr") {
        Some(x) => check_ast(&kv[1], x, cx),
        None => AstCheck::Mismatch,
    }
}

/// IRの式 `e` が、Map の値 `{"map": ...}` か。
fn is_map_value(e: &Json) -> bool {
    proof {
        reveal_strlit("map");
    }
    match one_exec(e) {
        Some((k, _)) => eqk(k, "map"),
        None => false,
    }
}

/// 配列リテラルの要素の配列 `b` が、IRの List の値 `e` を表すかを確かめる（[`list_value_rel`]）。
fn check_list_value<'a>(b: &'a Json, e: &'a Json, cx: &Cx<'a>) -> (r: AstCheck)
    ensures
        r is Verified ==> list_value_rel(*b, *e, actx(*cx)),
    decreases b, 3nat,
{
    proof {
        reveal_strlit("list");
        reveal_strlit("of");
        reveal_strlit("max");
        reveal_strlit("items");
    }
    let (k, o) = match one_exec(e) {
        Some(x) => x,
        None => return AstCheck::Mismatch,
    };
    if !eqk(k, "list") || get_exec(o, "of").is_none() || get_exec(o, "max").is_none() {
        return AstCheck::Mismatch;
    }
    let ys = match get_exec(o, "items") {
        Some(it) => match arr_exec(it) {
            Some(ys) => ys,
            None => return AstCheck::Mismatch,
        },
        None => return AstCheck::Mismatch,
    };
    let r = check_list(b, ys, 0, cx);
    proof {
        assert(ys@.skip(0) =~= ys@);
    }
    r
}

/// Hash の値が、IRの Map の値 `e` を表すかを確かめる（[`map_rel`]）。
fn check_map<'a>(b: &'a Json, e: &'a Json, cx: &Cx<'a>) -> (r: AstCheck)
    ensures
        r is Verified ==> map_rel(*b, *e, actx(*cx)),
    decreases b, 3nat,
{
    proof {
        lemma_arr_dec(*b);
        reveal_strlit("map");
        reveal_strlit("key");
        reveal_strlit("value");
        reveal_strlit("items");
    }
    let ps = match arr_exec(b) {
        Some(ps) => ps,
        None => return AstCheck::Unsupported,
    };
    let (k, o) = match one_exec(e) {
        Some(x) => x,
        None => return AstCheck::Mismatch,
    };
    if !eqk(k, "map") || get_exec(o, "key").is_none() || get_exec(o, "value").is_none() {
        return AstCheck::Mismatch;
    }
    let it = match get_exec(o, "items") {
        Some(it) => it,
        None => return AstCheck::Mismatch,
    };
    let ys = match arr_exec(it) {
        Some(ys) => ys,
        None => return AstCheck::Mismatch,
    };
    if ys.len() != ps.len() {
        return AstCheck::Mismatch;
    }
    let mut i = 0;
    while i < ps.len()
        invariant
            i <= ps@.len(),
            ys@.len() == ps@.len(),
            arr(*b) == Some(ps@),
            one(*e) == Some((k@, *o)),
            k@ == "map"@,
            get(*o, "key"@) is Some,
            get(*o, "value"@) is Some,
            get(*o, "items"@) == Some(*it),
            arr(*it) == Some(ys@),
            forall|q: int| 0 <= q < ps@.len() ==> decreases_to!(*b => #[trigger] ps@[q]),
            forall|q: int| 0 <= q < i ==> entry_rel(#[trigger] ps@[q], ys@[q], actx(*cx)),
        decreases ps.len() - i,
    {
        match check_entry(&ps[i], &ys[i], cx) {
            AstCheck::Verified => {},
            other => return other,
        }
        i += 1;
    }
    AstCheck::Verified
}

/// Hash の組が、IRの Map の組 `y` を表すかを確かめる（[`entry_rel`]）。
fn check_entry<'a>(p: &'a Json, y: &'a Json, cx: &Cx<'a>) -> (r: AstCheck)
    ensures
        r is Verified ==> entry_rel(*p, *y, actx(*cx)),
    decreases p, 2nat,
{
    proof {
        lemma_arr_dec(*p);
    }
    let kv = match arr_exec(p) {
        Some(kv) => kv,
        None => return AstCheck::Unsupported,
    };
    if kv.len() != 2 {
        return AstCheck::Unsupported;
    }
    let ky = match arr_exec(y) {
        Some(ky) => ky,
        None => return AstCheck::Mismatch,
    };
    if ky.len() != 2 {
        return AstCheck::Mismatch;
    }
    match check_ast(&kv[0], &ky[0], cx) {
        AstCheck::Verified => {},
        other => return other,
    }
    check_ast(&kv[1], &ky[1], cx)
}

/// 呼び出しの受け手が、定数 `Set` か（[`set_ctor`]）。
fn is_set_ctor(b: &Json) -> (r: bool)
    ensures
        r == set_ctor(*b),
{
    proof {
        reveal_strlit("receiver");
        reveal_strlit("constant");
        reveal_strlit("Set");
    }
    match get_exec(b, "receiver") {
        Some(r) => match one_exec(r) {
            Some((k, x)) => eqk(k, "constant") && match str_exec(x) {
                Some(n) => eqk(n, "Set"),
                None => false,
            },
            None => false,
        },
        None => false,
    }
}

/// `Set[a, ...]` の引数の配列 `argj` が、IRの Set の値 `e` を表すかを確かめる。
fn check_set<'a>(argj: &'a Json, e: &'a Json, cx: &Cx<'a>) -> (r: AstCheck)
    ensures
        r is Verified ==> (one(*e) matches Some((k, o)) && k == "set"@ && get(o, "of"@) is Some && (get(o, "items"@)
            matches Some(it) && (arr(it) matches Some(ys) && args_rel(*argj, ys, actx(*cx))))),
    decreases argj, 1nat,
{
    proof {
        reveal_strlit("set");
        reveal_strlit("of");
        reveal_strlit("items");
    }
    let (k, o) = match one_exec(e) {
        Some(x) => x,
        None => return AstCheck::Mismatch,
    };
    if !eqk(k, "set") || get_exec(o, "of").is_none() {
        return AstCheck::Mismatch;
    }
    let ys = match get_exec(o, "items") {
        Some(it) => match arr_exec(it) {
            Some(ys) => ys,
            None => return AstCheck::Mismatch,
        },
        None => return AstCheck::Mismatch,
    };
    let r = check_list(argj, ys, 0, cx);
    proof {
        assert(ys@.skip(0) =~= ys@);
    }
    r
}

/// `&&` と `||` の2つの式が、IRのキー `key` のオペランドを表すかを確かめる（[`pair_rel`]）。
fn check_pair<'a>(b: &'a Json, e: &'a Json, key: &str, cx: &Cx<'a>) -> (r:
    AstCheck)
    requires
        key.is_ascii(),
    ensures
        r is Verified ==> pair_rel(*b, ir_op(*e, key@), actx(*cx)),
    decreases b, 0nat,
{
    proof {
        lemma_arr_dec(*b);
    }
    let xs = match arr_exec(b) {
        Some(xs) => xs,
        None => return AstCheck::Unsupported,
    };
    if xs.len() != 2 {
        return AstCheck::Unsupported;
    }
    let ys = match ir_op_exec(e, key) {
        Some(ys) => ys,
        None => return AstCheck::Mismatch,
    };
    if ys.len() != 2 {
        return AstCheck::Mismatch;
    }
    match check_ast(&xs[0], &ys[0], cx) {
        AstCheck::Verified => check_ast(&xs[1], &ys[1], cx),
        other => other,
    }
}

/// 式の配列 `j` の各要素が、IRの式の列 `ys` の `from` 番目からを表すかを確かめる（[`args_rel`]）。
fn check_list<'a>(j: &'a Json, ys: &'a Vec<Json>, from: usize, cx: &Cx<'a>) -> (r:
    AstCheck)
    requires
        from <= ys@.len(),
    ensures
        r is Verified ==> args_rel(*j, ys@.skip(from as int), actx(*cx)),
    decreases j, 0nat,
{
    proof {
        lemma_arr_dec(*j);
    }
    let xs = match arr_exec(j) {
        Some(xs) => xs,
        None => return AstCheck::Unsupported,
    };
    let n = ys.len();
    if xs.len() != n - from {
        return AstCheck::Mismatch;
    }
    let ghost rest = ys@.skip(from as int);
    let mut i = 0;
    let mut k = from;
    while i < xs.len()
        invariant
            i <= xs@.len(),
            k == from + i,
            n == ys@.len(),
            xs@.len() == rest.len(),
            xs@.len() + from == ys@.len(),
            rest == ys@.skip(from as int),
            from <= ys@.len(),
            arr(*j) == Some(xs@),
            forall|q: int| 0 <= q < xs@.len() ==> decreases_to!(*j => #[trigger] xs@[q]),
            forall|q: int| 0 <= q < i ==> ast_rel(#[trigger] xs@[q], rest[q], actx(*cx)),
        decreases xs.len() - i,
    {
        proof {
            assert(rest[i as int] == ys@[k as int]);
        }
        match check_ast(&xs[i], &ys[k], cx) {
            AstCheck::Verified => {},
            other => return other,
        }
        i += 1;
        k += 1;
    }
    AstCheck::Verified
}

/// 呼び出しの受け手が、ブロックの引数（状態）か（[`on_state`]）。
fn is_on_state<'a>(b: &Json, cx: &Cx<'a>) -> (r: bool)
    ensures
        r == on_state(*b, actx(*cx)),
{
    let p = cx.p;
    proof {
        reveal_strlit("receiver");
        reveal_strlit("local");
    }
    match get_exec(b, "receiver") {
        Some(r) => match one_exec(r) {
            Some((k, x)) => eqk(k, "local") && match str_exec(x) {
                Some(s) => chars_eq(s, p),
                None => false,
            },
            None => false,
        },
        None => false,
    }
}

/// 受け手が遷移契約の遷移後の状態を指す引数か（[`on_next`]）。
fn is_on_next<'a>(b: &Json, cx: &Cx<'a>) -> (r: bool)
    ensures
        r == on_next(*b, actx(*cx)),
{
    proof {
        reveal_strlit("receiver");
        reveal_strlit("local");
    }
    if cx.post.len() < 1 {
        return false;
    }
    let t = &cx.post[0];
    proof {
        assert(strs(cx.post@)[0] == t@);
    }
    match get_exec(b, "receiver") {
        Some(r) => match one_exec(r) {
            Some((k, x)) => eqk(k, "local") && match str_exec(x) {
                Some(s) => chars_eq(s, t),
                None => false,
            },
            None => false,
        },
        None => false,
    }
}

/// `const(:name)` の名前 `name` が、定数の参照 `{"const": name}` を表すかを確かめる。
fn check_const_ref<'a>(name: &Vec<char>, e: &Json, cx: &Cx<'a>) -> (r: AstCheck)
    ensures
        r is Verified ==> index_of(strs(cx.consts@), name@) is Some && (one(*e) matches Some((k, x)) && k == "const"@
            && str_of(x) == Some(name@)),
{
    proof {
        reveal_strlit("const");
    }
    match index_of_exec(cx.consts, name) {
        Some(_) => match one_exec(e) {
            Some((k, x)) => if eqk(k, "const") && match str_exec(x) {
                Some(s) => chars_eq(s, name),
                None => false,
            } {
                AstCheck::Verified
            } else {
                AstCheck::Mismatch
            },
            None => AstCheck::Mismatch,
        },
        None => AstCheck::Unsupported,
    }
}

/// 再帰的な定義の呼び出しを確かめる（[`fn_call_rel`]）。`argj` は呼び出しの引数の配列。
fn check_fn_call<'a>(Ghost(b): Ghost<Json>, argj: &'a Json, name: &Vec<char>, e: &'a Json, cx: &Cx<'a>) -> (r: AstCheck)
    requires
        get(b, "arguments"@) == Some(*argj),
    ensures
        r is Verified ==> fn_call_rel(b, name@, *e, actx(*cx)),
    decreases b, 2nat,
{
    proof {
        lemma_get_dec(b);
        reveal_strlit("call");
        reveal_strlit("fn");
        reveal_strlit("args");
        reveal_strlit("arguments");
    }
    let o = match one_exec(e) {
        Some((k, o)) => if eqk(k, "call") {
            o
        } else {
            return AstCheck::Mismatch;
        },
        None => return AstCheck::Mismatch,
    };
    match get_exec(o, "fn") {
        Some(fj) => match str_exec(fj) {
            Some(f) => if !chars_eq(f, name) {
                return AstCheck::Mismatch;
            },
            None => return AstCheck::Mismatch,
        },
        None => return AstCheck::Mismatch,
    }
    let ys = match get_exec(o, "args") {
        Some(aj) => match arr_exec(aj) {
            Some(ys) => ys,
            None => return AstCheck::Mismatch,
        },
        None => return AstCheck::Mismatch,
    };
    let r = check_list(argj, ys, 0, cx);
    proof {
        assert(ys@.skip(0) =~= ys@);
    }
    r
}

/// 呼び出しが、IRの式 `e` を表すかを確かめる（[`call_rel`]）。
fn check_call<'a>(b: &'a Json, e: &'a Json, cx: &Cx<'a>) -> (r: AstCheck)
    ensures
        r is Verified ==> call_rel(*b, *e, actx(*cx)),
    decreases b, 3nat,
{
    proof {
        lemma_get_dec(*b);
        reveal_strlit("block");
        reveal_strlit("safe_navigation");
        reveal_strlit("name");
        reveal_strlit("arguments");
        reveal_strlit("receiver");
        reveal_strlit("var");
        reveal_strlit("const");
        reveal_strlit("next");
        reveal_strlit("ite");
        reveal_strlit("[]");
    }
    if present(b, "block").is_some() {
        return if matches!(get_exec(b, "receiver"), Some(Json::Null)) {
            check_quant(b, e, cx)
        } else {
            check_iter(b, e, cx)
        };
    }
    match get_exec(b, "safe_navigation") {
        Some(Json::Bool(false)) => {},
        _ => return AstCheck::Unsupported,
    }
    let name = match get_exec(b, "name") {
        Some(x) => match str_exec(x) {
            Some(s) => s,
            None => return AstCheck::Unsupported,
        },
        None => return AstCheck::Unsupported,
    };
    let argj = match get_exec(b, "arguments") {
        Some(x) => x,
        None => return AstCheck::Unsupported,
    };
    let args = match arr_exec(argj) {
        Some(xs) => xs,
        None => return AstCheck::Unsupported,
    };
    if is_on_state(b, cx) {
        if args.len() != 0 {
            return AstCheck::Unsupported;
        }
        if index_of_exec(cx.plocals, name).is_some() {
            let q = inst_name_exec(cx.pname, cx.pid, name);
            return match index_of_exec(cx.states, &q) {
                Some(i) => if is_var(e, i) {
                    AstCheck::Verified
                } else {
                    AstCheck::Mismatch
                },
                None => AstCheck::Mismatch,
            };
        }
        match index_of_exec(cx.states, name) {
            Some(i) => if is_var(e, i) {
                AstCheck::Verified
            } else {
                AstCheck::Mismatch
            },
            None => AstCheck::Unsupported,
        }
    } else if is_on_next(b, cx) {
        if args.len() != 0 {
            return AstCheck::Unsupported;
        }
        if index_of_exec(cx.plocals, name).is_some() {
            let q = inst_name_exec(cx.pname, cx.pid, name);
            return match index_of_exec(cx.states, &q) {
                Some(i) => if is_index_ref(e, "next", i) {
                    AstCheck::Verified
                } else {
                    AstCheck::Mismatch
                },
                None => AstCheck::Mismatch,
            };
        }
        match index_of_exec(cx.states, name) {
            Some(i) => if is_index_ref(e, "next", i) {
                AstCheck::Verified
            } else {
                AstCheck::Mismatch
            },
            None => AstCheck::Unsupported,
        }
    } else if is_set_ctor(b) {
        if !eqk(name, "[]") {
            return AstCheck::Unsupported;
        }
        check_set(argj, e, cx)
    } else if matches!(get_exec(b, "receiver"), Some(Json::Null)) {
        if let Some(cmp) = minmax_key_exec(name) {
            if args.len() != 2 {
                return AstCheck::Unsupported;
            }
            let ys = match ir_op_exec(e, "ite") {
                Some(ys) => ys,
                None => return AstCheck::Mismatch,
            };
            if ys.len() != 3 {
                return AstCheck::Mismatch;
            }
            let zs = match ir_op_exec(&ys[0], cmp) {
                Some(zs) => zs,
                None => return AstCheck::Mismatch,
            };
            match check_list(argj, zs, 0, cx) {
                AstCheck::Verified => {},
                other => return other,
            }
            proof {
                assert(zs@.skip(0) =~= zs@);
            }
            return check_list(argj, ys, 1, cx);
        }
        if let Some(key) = nary_key_exec(name) {
            if args.len() < 3 {
                return AstCheck::Unsupported;
            }
            let ys = match ir_op_exec(e, key) {
                Some(ys) => ys,
                None => return AstCheck::Mismatch,
            };
            let r = check_list(argj, ys, 0, cx);
            proof {
                assert(ys@.skip(0) =~= ys@);
            }
            return r;
        }
        let (key, n) = match function_key_exec(name) {
            Some(x) => x,
            None => {
                return if eqk(name, "const") {
                    if args.len() != 1 {
                        return AstCheck::Unsupported;
                    }
                    match symbol_of_exec(&args[0]) {
                        Some(c) => check_const_ref(c, e, cx),
                        None => AstCheck::Unsupported,
                    }
                } else {
                    check_fn_call(Ghost(*b), argj, name, e, cx)
                };
            },
        };
        if args.len() != n {
            return AstCheck::Unsupported;
        }
        let ys = match ir_op_exec(e, key) {
            Some(ys) => ys,
            None => return AstCheck::Mismatch,
        };
        let r = check_list(argj, ys, 0, cx);
        proof {
            assert(ys@.skip(0) =~= ys@);
        }
        r
    } else {
        match get_exec(b, "receiver") {
            Some(r) => match migration_of_exec(r, cx) {
                Some(m) => check_phase(m, name, args, e, cx),
                None => match qualifier_of_exec(r, cx) {
                    Some(q) => if args.len() != 0 {
                        AstCheck::Unsupported
                    } else {
                        match index_of_exec(cx.states, &qualified_name_exec(q, name)) {
                            Some(i) => if is_var(e, i) {
                                AstCheck::Verified
                            } else {
                                AstCheck::Mismatch
                            },
                            None => AstCheck::Unsupported,
                        }
                    },
                    None => match instance_of_exec(r, cx) {
                        Some((pn, id)) => if args.len() != 0 {
                            AstCheck::Unsupported
                        } else {
                            check_member(pn, id, name, e, cx)
                        },
                        None => check_method(b, name, args, e, cx),
                    },
                },
            },
            None => check_method(b, name, args, e, cx),
        }
    }
}

/// 受け手のない、ブロックを持たない呼び出し（[`type_call`] の実行版）。
fn type_call_exec(a: &Json) -> (r: Option<&Json>)
    ensures
        match r {
            Some(c) => type_call(*a) == Some(*c),
            None => type_call(*a) is None,
        },
{
    proof {
        reveal_strlit("call");
        reveal_strlit("receiver");
    }
    let (k, c) = match one_exec(a) {
        Some(kc) => kc,
        None => return None,
    };
    if !eqk(k, "call") || present(c, "receiver").is_some() {
        return None;
    }
    match plain_parts(c) {
        Some(_) => Some(c),
        None => None,
    }
}

/// 量化の範囲の型の書き方か（[`is_type`] の実行版）。
fn is_type_exec(a: &Json) -> (r: bool)
    ensures
        r == is_type(*a),
{
    proof {
        reveal_strlit("int");
        reveal_strlit("bool");
        reveal_strlit("option");
    }
    if symbol_of_exec(a).is_some() {
        return true;
    }
    match type_call_exec(a) {
        Some(c) => match plain_parts(c) {
            Some((name, _)) => eqk(name, "int") || eqk(name, "bool") || eqk(name, "option"),
            None => false,
        },
        None => false,
    }
}

/// 範囲の両端（[`range_of`] の実行版）。
fn range_of_exec(a: &Json) -> (r: Option<(&Json, &Json, bool)>)
    ensures
        match r {
            Some((x, y, e)) => range_of(*a) == Some((*x, *y, e)),
            None => range_of(*a) is None,
        },
{
    proof {
        reveal_strlit("range");
        reveal_strlit("exclusive_range");
    }
    let (k, x) = match one_exec(a) {
        Some(kx) => kx,
        None => return None,
    };
    let exclusive = eqk(k, "exclusive_range");
    if !eqk(k, "range") && !exclusive {
        return None;
    }
    match arr_exec(x) {
        Some(xs) => if xs.len() == 2 {
            Some((&xs[0], &xs[1], exclusive))
        } else {
            None
        },
        None => None,
    }
}

/// IRの型が整数の型 `l..h` か（[`int_type_is`] の実行版）。
fn int_type_is_exec(t: &Json, l: i128, h: i128) -> (r: bool)
    ensures
        r == int_type_is(*t, l as int, h as int),
{
    proof {
        reveal_strlit("int");
        reveal_strlit("min");
        reveal_strlit("max");
    }
    let (k, o) = match one_exec(t) {
        Some(ko) => ko,
        None => return false,
    };
    if !eqk(k, "int") {
        return false;
    }
    match o {
        Json::Obj(ms) => if ms.len() != 2 {
            return false;
        },
        _ => return false,
    }
    let low = match get_exec(o, "min") {
        Some(Json::Int(m)) => *m as i128 == l,
        _ => false,
    };
    let high = match get_exec(o, "max") {
        Some(Json::Int(m)) => *m as i128 == h,
        _ => false,
    };
    low && high
}

/// 入れ子のない型の書き方が、IRの型を表すかを確かめる（[`base_type_rel`]）。
fn base_type_rel_exec<'a>(a: &'a Json, t: &'a Json, cx: &Cx<'a>) -> (r: bool)
    ensures
        r ==> base_type_rel(*a, *t, actx(*cx)),
{
    proof {
        reveal_strlit("enum");
        reveal_strlit("bool");
        reveal_strlit("int");
    }
    if let Some(l) = symbol_of_exec(a) {
        return match one_exec(t) {
            Some((tk, tv)) => eqk(tk, "enum") && match str_exec(tv) {
                Some(v) => chars_eq(v, l),
                None => false,
            },
            None => false,
        };
    }
    let c = match type_call_exec(a) {
        Some(c) => c,
        None => return false,
    };
    let (name, args) = match plain_parts(c) {
        Some(na) => na,
        None => return false,
    };
    if eqk(name, "bool") {
        if args.len() != 0 {
            return false;
        }
        return match one_exec(t) {
            Some((tk, tv)) => eqk(tk, "bool") && match tv {
                Json::Obj(ms) => ms.len() == 0,
                _ => false,
            },
            None => false,
        };
    }
    if !eqk(name, "int") || args.len() != 1 {
        return false;
    }
    let (lo, hi, exclusive) = match range_of_exec(&args[0]) {
        Some(r) => r,
        None => return false,
    };
    let l = match instance_number_exec(lo, cx) {
        Some(l) => l,
        None => return false,
    };
    let h = match instance_number_exec(hi, cx) {
        Some(h) => h,
        None => return false,
    };
    // 終わりを含まない範囲の終わりが64ビット整数の最小値なら、1を引けない（引いた値は IR の整数にならない）。
    if exclusive && h <= i64::MIN as i128 {
        return false;
    }
    let last = if exclusive {
        h - 1
    } else {
        h
    };
    l <= last && int_type_is_exec(t, l, last)
}

/// 型の書き方が、IRの型を表すかを確かめる（[`type_rel`]）。
fn type_rel_exec<'a>(a: &'a Json, t: &'a Json, cx: &Cx<'a>) -> (r: bool)
    ensures
        r ==> type_rel(*a, *t, actx(*cx)),
{
    proof {
        reveal_strlit("option");
    }
    if base_type_rel_exec(a, t, cx) {
        return true;
    }
    let c = match type_call_exec(a) {
        Some(c) => c,
        None => return false,
    };
    let (name, args) = match plain_parts(c) {
        Some(na) => na,
        None => return false,
    };
    if !eqk(name, "option") || args.len() != 1 {
        return false;
    }
    match one_exec(t) {
        Some((tk, tv)) => eqk(tk, "option") && base_type_rel_exec(&args[0], tv, cx),
        None => false,
    }
}

/// 量化が、IRの式 `e` を表すかを確かめる（[`quant_rel`]）。
fn check_quant<'a>(b: &'a Json, e: &'a Json, cx: &Cx<'a>) -> (r: AstCheck)
    ensures
        r is Verified ==> quant_rel(*b, *e, actx(*cx)),
    decreases b, 2nat,
{
    proof {
        lemma_iter_body_dec(*b);
        lemma_get_dec(*b);
        reveal_strlit("block");
        reveal_strlit("safe_navigation");
        reveal_strlit("name");
        reveal_strlit("arguments");
        reveal_strlit("forall");
        reveal_strlit("exists");
        reveal_strlit("in");
        reveal_strlit("type");
        reveal_strlit("enum");
        reveal_strlit("body");
    }
    match get_exec(b, "safe_navigation") {
        Some(Json::Bool(false)) => {},
        _ => return AstCheck::Unsupported,
    }
    let name = match get_exec(b, "name") {
        Some(x) => match str_exec(x) {
            Some(s) => s,
            None => return AstCheck::Unsupported,
        },
        None => return AstCheck::Unsupported,
    };
    if !(eqk(name, "forall") || eqk(name, "exists")) {
        return AstCheck::Unsupported;
    }
    let argj = match get_exec(b, "arguments") {
        Some(x) => x,
        None => return AstCheck::Unsupported,
    };
    proof {
        lemma_arr_dec(*argj);
    }
    let args = match arr_exec(argj) {
        Some(xs) => xs,
        None => return AstCheck::Unsupported,
    };
    if args.len() != 1 {
        return AstCheck::Unsupported;
    }
    let blk = match get_exec(b, "block") {
        Some(x) => x,
        None => return AstCheck::Unsupported,
    };
    let (x, body) = match iter_block_exec(blk) {
        Some((x, None, body)) => (x, body),
        _ => return AstCheck::Unsupported,
    };
    if !fresh_exec(cx, x) {
        return AstCheck::Unsupported;
    }
    let (k, o) = match one_exec(e) {
        Some(ko) => ko,
        None => return AstCheck::Mismatch,
    };
    if !chars_eq(k, name) {
        return AstCheck::Mismatch;
    }
    let n = match get_exec(o, "name") {
        Some(nj) => match str_exec(nj) {
            Some(n) => n,
            None => return AstCheck::Mismatch,
        },
        None => return AstCheck::Mismatch,
    };
    if !ir_fresh_exec(cx, n) {
        return AstCheck::Unsupported;
    }
    let ir_body = match get_exec(o, "body") {
        Some(x) => x,
        None => return AstCheck::Mismatch,
    };
    if is_type_exec(&args[0]) {
        if present(o, "in").is_some() {
            return AstCheck::Mismatch;
        }
        let same = match get_exec(o, "type") {
            Some(t) => type_rel_exec(&args[0], t, cx),
            None => false,
        };
        if !same {
            return AstCheck::Mismatch;
        }
    } else {
        if present(o, "type").is_some() {
            return AstCheck::Mismatch;
        }
        let over = match get_exec(o, "in") {
            Some(x) => x,
            None => return AstCheck::Mismatch,
        };
        match check_ast(&args[0], over, cx) {
            AstCheck::Verified => {},
            other => return other,
        }
    }
    let bq = BoundExec { name: x, process: x, id: 0, number: false, quant: true, ir: Some(n) };
    let cq = push_bound(cx, bq);
    proof {
        assert(bound_view(bq) == Bound { name: x@, process: x@, id: 0, number: false, quant: true, ir: n@ });
    }
    check_ast(body, ir_body, &cq)
}

/// インスタンスをたどる書き方が、IRの式 `e` を表すかを確かめる（[`iter_rel`]）。
#[verifier::loop_isolation(false)]
fn check_iter<'a>(b: &'a Json, e: &'a Json, cx: &Cx<'a>) -> (r: AstCheck)
    ensures
        r is Verified ==> iter_rel(*b, *e, actx(*cx)),
    decreases b, 2nat,
{
    proof {
        lemma_iter_body_dec(*b);
        reveal_strlit("block");
        reveal_strlit("safe_navigation");
        reveal_strlit("name");
        reveal_strlit("arguments");
        reveal_strlit("receiver");
        reveal_strlit("all?");
        reveal_strlit("any?");
        reveal_strlit("count");
    }
    match get_exec(b, "safe_navigation") {
        Some(Json::Bool(false)) => {},
        _ => return AstCheck::Unsupported,
    }
    let name = match get_exec(b, "name") {
        Some(x) => match str_exec(x) {
            Some(s) => s,
            None => return AstCheck::Unsupported,
        },
        None => return AstCheck::Unsupported,
    };
    if !(eqk(name, "all?") || eqk(name, "any?") || eqk(name, "count")) {
        return AstCheck::Unsupported;
    }
    match get_exec(b, "arguments") {
        Some(x) => match arr_exec(x) {
            Some(xs) => if xs.len() != 0 {
                return AstCheck::Unsupported;
            },
            None => return AstCheck::Unsupported,
        },
        None => return AstCheck::Unsupported,
    }
    let rcv = match get_exec(b, "receiver") {
        Some(x) => x,
        None => return AstCheck::Unsupported,
    };
    let blk = match get_exec(b, "block") {
        Some(x) => x,
        None => return AstCheck::Unsupported,
    };
    let (pn, n) = match process_of_exec(rcv, cx) {
        Some(x) => x,
        None => return AstCheck::Unsupported,
    };
    let (w, num, body) = match iter_block_exec(blk) {
        Some(x) => x,
        None => return AstCheck::Unsupported,
    };
    if !fresh_exec(cx, w) {
        return AstCheck::Unsupported;
    }
    if let Some(i) = num {
        if !fresh_exec(cx, i) || chars_eq(i, w) {
            return AstCheck::Unsupported;
        }
    }
    let ts = match iter_terms_exec(name, e, n) {
        Some(ts) => ts,
        None => return AstCheck::Mismatch,
    };
    if ts.len() != n {
        return AstCheck::Mismatch;
    }
    let ghost numv = opt_view(num);
    let mut j = 0;
    while j < n
        invariant
            j <= n,
            ts@.len() == n,
            decreases_to!(*b => *body),
            forall|q: int|
                0 <= q < j ==> (#[trigger] term_body(name@, derefs(ts@)[q]) matches Some(c) && ast_rel(
                    *body,
                    c,
                    iter_cx(actx(*cx), w@, numv, pn@, q as nat),
                )),
        decreases n - j,
    {
        let c = match term_body_exec(name, ts[j]) {
            Some(c) => c,
            None => return AstCheck::Mismatch,
        };
        let b1 = BoundExec { name: w, process: pn, id: j, number: false, quant: false, ir: None };
        let c1 = push_bound(cx, b1);
        proof {
            assert(bound_view(b1) == Bound {
                name: w@,
                process: pn@,
                id: j as nat,
                number: false,
                quant: false,
                ir: Seq::empty(),
            });
        }
        let cj = match num {
            Some(i) => {
                let b2 = BoundExec { name: i, process: pn, id: j, number: true, quant: false, ir: None };
                let c2 = push_bound(&c1, b2);
                proof {
                    assert(bound_view(b2) == Bound {
                        name: i@,
                        process: pn@,
                        id: j as nat,
                        number: true,
                        quant: false,
                        ir: Seq::empty(),
                    });
                    assert(numv == Some(i@));
                }
                c2
            },
            None => c1,
        };
        proof {
            assert(actx(cj) == iter_cx(actx(*cx), w@, numv, pn@, j as nat));
        }
        match check_ast(body, c, &cj) {
            AstCheck::Verified => {},
            other => return other,
        }
        j += 1;
    }
    AstCheck::Verified
}

/// 受け手のある呼び出しが、IRの式 `e` を表すかを確かめる（[`method_rel`]）。
fn check_method<'a>(b: &'a Json, name: &Vec<char>, args: &Vec<Json>, e: &'a Json, cx: &Cx<'a>) -> (r: AstCheck)
    ensures
        r is Verified ==> method_rel(*b, name@, args@, *e, actx(*cx)),
    decreases b, 2nat,
{
    proof {
        reveal_strlit("include?");
        reveal_strlit("delete");
        reveal_strlit("remove");
        reveal_strlit("[]");
        reveal_strlit("-@");
        reveal_strlit("sub");
        reveal_strlit("int");
        reveal_strlit("contains");
        reveal_strlit("get");
        reveal_strlit("at");
        reveal_strlit("field");
        reveal_strlit("nth");
        reveal_strlit("of");
        reveal_strlit("name");
        reveal_strlit("index");
    }
    if let Some(key) = binary_key_exec(name) {
        if args.len() != 1 {
            return AstCheck::Unsupported;
        }
        return check_bin(b, e, key, cx);
    }
    if eqk(name, "include?") {
        if args.len() != 1 {
            return AstCheck::Unsupported;
        }
        return check_bin(b, e, "contains", cx);
    }
    if eqk(name, "delete") {
        if args.len() != 1 {
            return AstCheck::Unsupported;
        }
        return match one_exec(e) {
            Some((k, _)) => if eqk(k, "remove") {
                check_bin(b, e, "remove", cx)
            } else {
                check_bin(b, e, "delete", cx)
            },
            None => AstCheck::Mismatch,
        };
    }
    if let Some((key, n)) = method_key_exec(name) {
        if args.len() != n {
            return AstCheck::Unsupported;
        }
        return check_nary(b, e, key, n, cx);
    }
    if eqk(name, "[]") {
        if args.len() != 1 {
            return AstCheck::Unsupported;
        }
        let (k, o) = match one_exec(e) {
            Some(x) => x,
            None => return AstCheck::Mismatch,
        };
        if eqk(k, "get") {
            return check_bin(b, e, "get", cx);
        }
        if eqk(k, "at") {
            return check_bin(b, e, "at", cx);
        }
        let of = match get_exec(o, "of") {
            Some(x) => x,
            None => return AstCheck::Mismatch,
        };
        if eqk(k, "field") {
            let l = match symbol_of_exec(&args[0]) {
                Some(l) => l,
                None => return AstCheck::Mismatch,
            };
            let same = match get_exec(o, "name") {
                Some(nm) => match str_exec(nm) {
                    Some(x) => chars_eq(x, l),
                    None => false,
                },
                None => false,
            };
            if !same {
                return AstCheck::Mismatch;
            }
            return check_receiver(b, of, cx);
        }
        if eqk(k, "nth") {
            let n = match integer_of_exec(&args[0]) {
                Some(n) => n,
                None => return AstCheck::Mismatch,
            };
            let same = match get_exec(o, "index") {
                Some(Json::Int(m)) => *m == n,
                _ => false,
            };
            if !same {
                return AstCheck::Mismatch;
            }
            return check_receiver(b, of, cx);
        }
        return AstCheck::Mismatch;
    }
    if eqk(name, "-@") {
        if args.len() != 0 {
            return AstCheck::Unsupported;
        }
        let ys = match ir_op_exec(e, "sub") {
            Some(ys) => ys,
            None => return AstCheck::Mismatch,
        };
        if ys.len() != 2 {
            return AstCheck::Mismatch;
        }
        let zero = match one_exec(&ys[0]) {
            Some((k, Json::Int(0))) => eqk(k, "int"),
            _ => false,
        };
        if !zero {
            return AstCheck::Mismatch;
        }
        return check_receiver(b, &ys[1], cx);
    }
    let key = match unary_key_exec(name) {
        Some(key) => key,
        None => return AstCheck::Unsupported,
    };
    if args.len() != 0 {
        return AstCheck::Unsupported;
    }
    let ys = match ir_op_exec(e, key) {
        Some(ys) => ys,
        None => return AstCheck::Mismatch,
    };
    if ys.len() != 1 {
        return AstCheck::Mismatch;
    }
    check_receiver(b, &ys[0], cx)
}

/// 受け手と1つの引数が、IRのキー `key` の2つのオペランドを表すかを確かめる（[`bin_rel`]）。
fn check_bin<'a>(b: &'a Json, e: &'a Json, key: &str, cx: &Cx<'a>) -> (r:
    AstCheck)
    requires
        key.is_ascii(),
    ensures
        r is Verified ==> bin_rel(*b, ir_op(*e, key@), actx(*cx)),
    decreases b, 1nat,
{
    proof {
        lemma_get_dec(*b);
        reveal_strlit("arguments");
    }
    let ys = match ir_op_exec(e, key) {
        Some(ys) => ys,
        None => return AstCheck::Mismatch,
    };
    if ys.len() != 2 {
        return AstCheck::Mismatch;
    }
    match check_receiver(b, &ys[0], cx) {
        AstCheck::Verified => {},
        other => return other,
    }
    match get_exec(b, "arguments") {
        Some(argj) => check_list(argj, ys, 1, cx),
        None => AstCheck::Unsupported,
    }
}

/// 受け手と `n` 個の引数が、IRのキー `key` の `n + 1` 個のオペランドを表すかを確かめる（[`nary_rel`]）。
fn check_nary<'a>(b: &'a Json, e: &'a Json, key: &str, n: usize, cx: &Cx<'a>) -> (r: AstCheck)
    requires
        key.is_ascii(),
    ensures
        r is Verified ==> nary_rel(*b, ir_op(*e, key@), n as nat, actx(*cx)),
    decreases b, 1nat,
{
    proof {
        lemma_get_dec(*b);
        reveal_strlit("arguments");
    }
    let ys = match ir_op_exec(e, key) {
        Some(ys) => ys,
        None => return AstCheck::Mismatch,
    };
    if ys.len() < 1 || ys.len() - 1 != n {
        return AstCheck::Mismatch;
    }
    match check_receiver(b, &ys[0], cx) {
        AstCheck::Verified => {},
        other => return other,
    }
    match get_exec(b, "arguments") {
        Some(argj) => check_list(argj, ys, 1, cx),
        None => AstCheck::Unsupported,
    }
}

/// 呼び出しの受け手が、IRの式 `e` を表すかを確かめる（[`receiver_rel`]）。
fn check_receiver<'a>(b: &'a Json, e: &'a Json, cx: &Cx<'a>) -> (r: AstCheck)
    ensures
        r is Verified ==> receiver_rel(*b, *e, actx(*cx)),
    decreases b, 0nat,
{
    proof {
        lemma_get_dec(*b);
        reveal_strlit("receiver");
    }
    match get_exec(b, "receiver") {
        Some(r) => check_ast(r, e, cx),
        None => AstCheck::Unsupported,
    }
}

// ---- 宣言 ----

proof fn lemma_index_of_bound(s: Seq<Seq<char>>, x: Seq<char>)
    ensures
        index_of(s, x) matches Some(i) ==> 0 <= i < s.len(),
    decreases s.len(),
{
    if s.len() > 0 && s[0] != x {
        lemma_index_of_bound(s.drop_first(), x);
    }
}

/// オブジェクトの `name` の文字列（[`name_of`] の実行版）。
pub(crate) fn name_of_exec(j: &Json) -> (r: Vec<char>)
    ensures
        r@ == name_of(*j),
{
    proof {
        reveal_strlit("name");
    }
    match get_exec(j, "name") {
        Some(Json::Str(s)) => copy_chars(s),
        _ => Vec::new(),
    }
}

/// IRの定義の列 `k` の名前の列（[`names_in`] の実行版）。
pub(crate) fn names_in_exec(ir: &Json, k: &str) -> (r: Vec<Vec<char>>)
    requires
        k.is_ascii(),
    ensures
        strs(r@) == names_in(*ir, k@),
{
    let xs = match present(ir, k) {
        None => {
            let out: Vec<Vec<char>> = Vec::new();
            proof {
                assert(strs(out@) =~= names_in(*ir, k@));
            }
            return out;
        },
        Some(x) => match arr_exec(x) {
            Some(xs) => xs,
            None => {
                let out: Vec<Vec<char>> = Vec::new();
                proof {
                    assert(strs(out@) =~= names_in(*ir, k@));
                }
                return out;
            },
        },
    };
    let mut out: Vec<Vec<char>> = Vec::new();
    let mut i = 0;
    while i < xs.len()
        invariant
            i <= xs@.len(),
            opt_arr(*ir, k@) == Some(xs@),
            strs(out@) =~= xs@.take(i as int).map_values(|x: Json| name_of(x)),
        decreases xs.len() - i,
    {
        let n = name_of_exec(&xs[i]);
        let ghost before = out@;
        out.push(n);
        proof {
            assert(xs@.take(i as int + 1) =~= xs@.take(i as int).push(xs@[i as int]));
            assert(strs(out@) =~= strs(before).push(name_of(xs@[i as int])));
            assert(xs@.take(i as int + 1).map_values(|x: Json| name_of(x)) =~= xs@.take(i as int).map_values(
                |x: Json| name_of(x),
            ).push(name_of(xs@[i as int])));
        }
        i += 1;
    }
    proof {
        assert(xs@.take(xs@.len() as int) =~= xs@);
    }
    out
}

/// ブロックが、IRの式 `e` を表すかを確かめる（[`block_rel`]）。
fn check_block(
    a: &Json,
    e: &Json,
    states: &Vec<Vec<char>>,
    consts: &Vec<Vec<char>>,
    procs: &Vec<Vec<char>>,
    counts: &Vec<usize>,
    vnames: &Vec<Vec<char>>,
    vals: &Vec<Json>,
    phases: &Vec<Json>,
) -> (r: AstCheck)
    ensures
        r is Verified ==> block_rel(
            *a,
            *e,
            strs(states@),
            strs(consts@),
            strs(procs@),
            nats(counts@),
            strs(vnames@),
            vals@,
            phases@,
        ),
{
    proof {
        reveal_strlit("block");
        reveal_strlit("parameters");
        reveal_strlit("body");
    }
    let (k, b) = match one_exec(a) {
        Some(x) => x,
        None => return AstCheck::Unsupported,
    };
    if !eqk(k, "block") {
        return AstCheck::Unsupported;
    }
    let ps = match get_exec(b, "parameters") {
        Some(x) => match arr_exec(x) {
            Some(ps) => ps,
            None => return AstCheck::Unsupported,
        },
        None => return AstCheck::Unsupported,
    };
    let body = match get_exec(b, "body") {
        Some(x) => match arr_exec(x) {
            Some(xs) => xs,
            None => return AstCheck::Unsupported,
        },
        None => return AstCheck::Unsupported,
    };
    if ps.len() != 1 || body.len() != 1 {
        return AstCheck::Unsupported;
    }
    let p = match str_exec(&ps[0]) {
        Some(p) => p,
        None => return AstCheck::Unsupported,
    };
    let none: Vec<Vec<char>> = Vec::new();
    let nochars: Vec<char> = Vec::new();
    let cx = Cx {
        p,
        states,
        consts,
        procs,
        counts,
        binds: Vec::new(),
        params: &none,
        locals: &none,
        choices: &none,
        post: &none,
        vnames,
        vals,
        phases,
        pname: &nochars,
        pid: 0,
        pparam: &nochars,
        plocals: &none,
    };
    proof {
        assert(bounds(cx.binds@) =~= Seq::<Bound>::empty());
        assert(strs(none@) =~= Seq::<Seq<char>>::empty());
    }
    check_ast(&body[0], e, &cx)
}

/// 文字列の配列の、文字列の列（[`str_list`] の実行版）。
fn str_list_exec(j: &Json) -> (r: Option<Vec<Vec<char>>>)
    ensures
        r matches Some(v) ==> str_list(*j) == Some(strs(v@)),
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
            Some(s) => out.push(copy_chars(s)),
            None => return None,
        }
        i += 1;
    }
    proof {
        assert(strs(out@) =~= xs@.map_values(|x: Json| str_of(x)->Some_0));
    }
    Some(out)
}

/// 名前の列の、先頭を除いた写し。
fn tail_names(v: &Vec<Vec<char>>) -> (r: Vec<Vec<char>>)
    requires
        v@.len() >= 1,
    ensures
        strs(r@) == strs(v@).drop_first(),
{
    let mut out: Vec<Vec<char>> = Vec::new();
    let mut i = 1;
    while i < v.len()
        invariant
            1 <= i <= v@.len(),
            out@.len() == i - 1,
            forall|q: int| 0 <= q < out@.len() ==> #[trigger] out@[q]@ == v@[q + 1]@,
        decreases v.len() - i,
    {
        out.push(copy_chars(&v[i]));
        i += 1;
    }
    proof {
        assert(strs(out@) =~= strs(v@).drop_first());
    }
    out
}

/// 引数を取らないブロックが、IRの式 `e` を表すかを確かめる（[`gblock_rel`]）。
fn check_gblock<'a>(a: &'a Json, e: &'a Json, cx: &Cx<'a>) -> (r: AstCheck)
    ensures
        r is Verified ==> gblock_rel(*a, *e, actx(*cx)),
{
    proof {
        reveal_strlit("block");
        reveal_strlit("parameters");
        reveal_strlit("body");
    }
    let (k, b) = match one_exec(a) {
        Some(x) => x,
        None => return AstCheck::Unsupported,
    };
    if !eqk(k, "block") {
        return AstCheck::Unsupported;
    }
    match get_exec(b, "parameters") {
        Some(x) => match arr_exec(x) {
            Some(ps) => if ps.len() != 0 {
                return AstCheck::Unsupported;
            } else {
                proof {
                    assert(ps@ =~= Seq::<Json>::empty());
                }
            },
            None => return AstCheck::Unsupported,
        },
        None => return AstCheck::Unsupported,
    }
    let body = match get_exec(b, "body") {
        Some(x) => match arr_exec(x) {
            Some(xs) => xs,
            None => return AstCheck::Unsupported,
        },
        None => return AstCheck::Unsupported,
    };
    if body.len() != 1 {
        return AstCheck::Unsupported;
    }
    check_ast(&body[0], e, cx)
}

/// 操作の式の記録の外側の名前 `{"scope": {"parameters", "choices"}}` を読む（[`action_cx`]）。
/// 返すのは、操作のブロックの引数の名前、そのうちの公開引数の名前、内部選択を代入した局所変数の名前、IRの内部選択の名前。
fn scope_exec(d: &Json, act: &Json) -> (r: Option<(Vec<Vec<char>>, Vec<Vec<char>>, Vec<Vec<char>>, Vec<Vec<char>>)>)
    ensures
        r matches Some((ps, params, ls, choices)) ==> ps@.len() >= 1 && (proc_scope(*d, *act) is Some ==> forall|
            st: Seq<Seq<char>>,
            co: Seq<Seq<char>>,
            pr: Seq<Seq<char>>,
            cn: Seq<nat>,
        |
            #[trigger] action_cx(*d, *act, st, co, pr, cn) == Some(
                AstCtx {
                    param: ps@[0]@,
                    states: st,
                    consts: co,
                    procs: pr,
                    counts: cn,
                    binds: Seq::empty(),
                    params: strs(params@),
                    locals: strs(ls@),
                    choices: strs(choices@),
                    post: Seq::empty(),
                    vnames: names_in(*d, "values"@),
                    vals: values_of(*d),
                    phases: phases_of(*d),
                    pname: proc_scope(*d, *act)->Some_0.0,
                    pid: proc_scope(*d, *act)->Some_0.1,
                    pparam: proc_scope(*d, *act)->Some_0.2,
                    plocals: proc_scope(*d, *act)->Some_0.3,
                },
            )),
{
    proof {
        reveal_strlit("scope");
        reveal_strlit("parameters");
        reveal_strlit("choices");
    }
    let sc = match get_exec(d, "scope") {
        Some(sc) => sc,
        None => return None,
    };
    let (pj, cj) = match (get_exec(sc, "parameters"), get_exec(sc, "choices")) {
        (Some(pj), Some(cj)) => (pj, cj),
        _ => return None,
    };
    let (ps, ls) = match (str_list_exec(pj), str_list_exec(cj)) {
        (Some(ps), Some(ls)) => (ps, ls),
        _ => return None,
    };
    if ps.len() < 1 {
        return None;
    }
    let params = tail_names(&ps);
    let choices = names_in_exec(act, "choices");
    proof {
        assert(strs(ps@)[0] == ps@[0]@);
    }
    Some((ps, params, ls, choices))
}

pub open spec fn opt_nat(k: Option<usize>) -> Option<nat> {
    match k {
        Some(t) => Some(t as nat),
        None => None,
    }
}

pub open spec fn opt_json<'a>(a: Option<&'a Json>) -> Option<Json> {
    match a {
        Some(x) => Some(*x),
        None => None,
    }
}

/// 受理と拒否の枝が、IRの式 `e` を表すかを確かめる（[`arm_rel`]）。
fn check_arm<'a>(a: Option<&'a Json>, e: &'a Json, cx: &Cx<'a>, keep: Option<usize>) -> (r: AstCheck)
    ensures
        r is Verified ==> arm_rel(opt_json(a), *e, actx(*cx), opt_nat(keep)),
{
    proof {
        reveal_strlit("var");
    }
    match a {
        Some(x) => check_gblock(x, e, cx),
        None => match keep {
            Some(t) => if is_index_ref(e, "var", t) {
                AstCheck::Verified
            } else {
                AstCheck::Mismatch
            },
            None => AstCheck::Mismatch,
        },
    }
}

/// 更新式と出力の記録の値が、IRの式 `e` を表すかを確かめる（[`value_rel`]）。
fn check_value<'a>(v: &'a Json, e: &'a Json, cx: &Cx<'a>, keep: Option<usize>) -> (r: AstCheck)
    ensures
        r is Verified ==> value_rel(*v, *e, actx(*cx), opt_nat(keep)),
{
    proof {
        reveal_strlit("block");
        reveal_strlit("branch");
        reveal_strlit("condition");
        reveal_strlit("accept");
        reveal_strlit("reject");
        reveal_strlit("ite");
    }
    let (k, b) = match one_exec(v) {
        Some(x) => x,
        None => return AstCheck::Unsupported,
    };
    if eqk(k, "block") {
        return check_gblock(v, e, cx);
    }
    if !eqk(k, "branch") {
        return AstCheck::Unsupported;
    }
    let c = match get_exec(b, "condition") {
        Some(c) => c,
        None => return AstCheck::Mismatch,
    };
    let ys = match ir_op_exec(e, "ite") {
        Some(ys) => ys,
        None => return AstCheck::Mismatch,
    };
    if ys.len() != 3 {
        return AstCheck::Mismatch;
    }
    match check_gblock(c, &ys[0], cx) {
        AstCheck::Verified => {},
        other => return other,
    }
    match check_arm(get_exec(b, "accept"), &ys[1], cx, keep) {
        AstCheck::Verified => {},
        other => return other,
    }
    check_arm(get_exec(b, "reject"), &ys[2], cx, keep)
}

/// 更新式の記録が、IRの操作 `act` の更新に対応するかを確かめる（[`update_rel`]）。
#[verifier::loop_isolation(false)]
fn check_update(
    d: &Json,
    act: &Json,
    states: &Vec<Vec<char>>,
    consts: &Vec<Vec<char>>,
    procs: &Vec<Vec<char>>,
    counts: &Vec<usize>,
) -> (r: AstCheck)
    ensures
        r is Verified ==> update_rel(*d, *act, strs(states@), strs(consts@), strs(procs@), nats(counts@)),
{
    proof {
        reveal_strlit("value");
        reveal_strlit("target");
        reveal_strlit("updates");
        reveal_strlit("expr");
    }
    let v = match get_exec(d, "value") {
        Some(v) => v,
        None => return AstCheck::Mismatch,
    };
    let (ps, params, ls, choices) = match scope_exec(d, act) {
        Some(x) => x,
        None => return AstCheck::Mismatch,
    };
    proof {
        reveal_strlit("values");
    }
    let vn = names_in_exec(d, "values");
    let empty: Vec<Json> = Vec::new();
    let vals = match values_exec(d, &empty) {
        Some(v) => v,
        None => return AstCheck::Mismatch,
    };
    let phs = match phases_exec(d, &empty) {
        Some(v) => v,
        None => return AstCheck::Mismatch,
    };
    let (pn, pid, pp, pl) = match proc_scope_exec(d, act) {
        Some(x) => x,
        None => return AstCheck::Mismatch,
    };
    let none: Vec<Vec<char>> = Vec::new();
    let cx = Cx {
        p: &ps[0],
        states,
        consts,
        procs,
        counts,
        binds: Vec::new(),
        params: &params,
        locals: &ls,
        choices: &choices,
        post: &none,
        vnames: &vn,
        vals,
        phases: phs,
        pname: &pn,
        pid,
        pparam: &pp,
        plocals: &pl,
    };
    proof {
        assert(bounds(cx.binds@) =~= Seq::<Bound>::empty());
        assert(strs(none@) =~= Seq::<Seq<char>>::empty());
        assert(action_cx(*d, *act, strs(states@), strs(consts@), strs(procs@), nats(counts@)) == Some(actx(cx)));
    }
    let t = match get_exec(d, "target") {
        Some(tj) => match str_exec(tj) {
            Some(t) => t,
            None => return AstCheck::Mismatch,
        },
        None => return AstCheck::Mismatch,
    };
    let i = match index_of_exec(states, t) {
        Some(i) => i,
        None => return AstCheck::Mismatch,
    };
    let us = match present(act, "updates") {
        Some(x) => match arr_exec(x) {
            Some(us) => us,
            None => return AstCheck::Mismatch,
        },
        None => return AstCheck::Mismatch,
    };
    let mut k = 0;
    while k < us.len()
        invariant
            k <= us@.len(),
        decreases us.len() - k,
    {
        match get_exec(&us[k], "target") {
            Some(tj) => if is_nat(tj, i) {
                let e = match get_exec(&us[k], "expr") {
                    Some(e) => e,
                    None => return AstCheck::Mismatch,
                };
                return match check_value(v, e, &cx, Some(i)) {
                    AstCheck::Verified => {
                        proof {
                            let kk = k as int;
                            assert(get(us@[kk], "target"@) is Some && nat_of(at(us@[kk], "target"@)) == Some(
                                i as nat,
                            ) && get(us@[kk], "expr"@) is Some && value_rel(
                                at(*d, "value"@),
                                at(us@[kk], "expr"@),
                                actx(cx),
                                Some(i as nat),
                            ));
                        }
                        AstCheck::Verified
                    },
                    other => other,
                };
            },
            None => {},
        }
        k += 1;
    }
    AstCheck::Mismatch
}

/// IRの式 `e` が、ラベル `t` の Enum の値か（[`enum_variant`]）。
fn is_variant(e: &Json, t: &Vec<char>) -> (r: bool)
    ensures
        r ==> enum_variant(*e) == Some(t@),
{
    proof {
        reveal_strlit("enum");
        reveal_strlit("type");
        reveal_strlit("variant");
    }
    let (key, o) = match one_exec(e) {
        Some(x) => x,
        None => return false,
    };
    if !eqk(key, "enum") {
        return false;
    }
    match get_exec(o, "type") {
        Some(ty) => if str_exec(ty).is_none() {
            return false;
        },
        None => return false,
    }
    match get_exec(o, "variant") {
        Some(v) => match str_exec(v) {
            Some(x) => chars_eq(x, t),
            None => false,
        },
        None => false,
    }
}

/// goto の列の `j` 番目からが、式 `e` の条件の連なりを表すかを確かめる（[`goto_chain`]）。
fn check_chain<'a>(gs: &'a Vec<Json>, j: usize, e: &'a Json, cx: &Cx<'a>) -> (r: AstCheck)
    requires
        j <= gs@.len(),
    ensures
        r is Verified ==> goto_chain(gs@.skip(j as int), *e, actx(*cx)),
    decreases gs@.len() - j,
{
    proof {
        reveal_strlit("ite");
        reveal_strlit("block");
        reveal_strlit("target");
    }
    if j == gs.len() {
        proof {
            assert(gs@.skip(j as int).len() == 0);
        }
        return AstCheck::Verified;
    }
    let ys = match ir_op_exec(e, "ite") {
        Some(ys) => ys,
        None => return AstCheck::Mismatch,
    };
    if ys.len() != 3 {
        return AstCheck::Mismatch;
    }
    let b = match get_exec(&gs[j], "block") {
        Some(b) => b,
        None => return AstCheck::Mismatch,
    };
    let t = match get_exec(&gs[j], "target") {
        Some(tj) => match str_exec(tj) {
            Some(t) => t,
            None => return AstCheck::Mismatch,
        },
        None => return AstCheck::Mismatch,
    };
    match check_gblock(b, &ys[0], cx) {
        AstCheck::Verified => {},
        other => return other,
    }
    if !is_variant(&ys[1], t) {
        return AstCheck::Mismatch;
    }
    let r = check_chain(gs, j + 1, &ys[2], cx);
    proof {
        let s = gs@.skip(j as int);
        assert(s[0] == gs@[j as int]);
        assert(s.drop_first() =~= gs@.skip(j + 1));
    }
    r
}

/// goto の記録が、IRの操作 `act` のプログラムカウンタの更新に対応するかを確かめる（[`goto_rel`]）。
#[verifier::loop_isolation(false)]
fn check_goto(
    d: &Json,
    act: &Json,
    states: &Vec<Vec<char>>,
    consts: &Vec<Vec<char>>,
    procs: &Vec<Vec<char>>,
    counts: &Vec<usize>,
) -> (r: AstCheck)
    ensures
        r is Verified ==> goto_rel(*d, *act, strs(states@), strs(consts@), strs(procs@), nats(counts@)),
{
    proof {
        reveal_strlit("gotos");
        reveal_strlit("updates");
        reveal_strlit("target");
        reveal_strlit("expr");
        reveal_strlit("values");
    }
    let gs = match get_exec(d, "gotos") {
        Some(x) => match arr_exec(x) {
            Some(gs) => gs,
            None => return AstCheck::Mismatch,
        },
        None => return AstCheck::Mismatch,
    };
    let (ps, params, ls, choices) = match scope_exec(d, act) {
        Some(x) => x,
        None => return AstCheck::Mismatch,
    };
    let vn = names_in_exec(d, "values");
    let empty: Vec<Json> = Vec::new();
    let vals = match values_exec(d, &empty) {
        Some(v) => v,
        None => return AstCheck::Mismatch,
    };
    let phs = match phases_exec(d, &empty) {
        Some(v) => v,
        None => return AstCheck::Mismatch,
    };
    let (pn, pid, pp, pl) = match proc_scope_exec(d, act) {
        Some(x) => x,
        None => return AstCheck::Mismatch,
    };
    if pn.len() == 0 {
        return AstCheck::Mismatch;
    }
    let none: Vec<Vec<char>> = Vec::new();
    let cx = Cx {
        p: &ps[0],
        states,
        consts,
        procs,
        counts,
        binds: Vec::new(),
        params: &params,
        locals: &ls,
        choices: &choices,
        post: &none,
        vnames: &vn,
        vals,
        phases: phs,
        pname: &pn,
        pid,
        pparam: &pp,
        plocals: &pl,
    };
    proof {
        assert(bounds(cx.binds@) =~= Seq::<Bound>::empty());
        assert(strs(none@) =~= Seq::<Seq<char>>::empty());
        assert(action_cx(*d, *act, strs(states@), strs(consts@), strs(procs@), nats(counts@)) == Some(actx(cx)));
    }
    let pc = inst_name_exec(&pn, pid, &pc_chars());
    let i = match index_of_exec(states, &pc) {
        Some(i) => i,
        None => return AstCheck::Mismatch,
    };
    let us = match present(act, "updates") {
        Some(x) => match arr_exec(x) {
            Some(us) => us,
            None => return AstCheck::Mismatch,
        },
        None => return AstCheck::Mismatch,
    };
    let mut k = 0;
    while k < us.len()
        invariant
            k <= us@.len(),
        decreases us.len() - k,
    {
        match get_exec(&us[k], "target") {
            Some(tj) => if is_nat(tj, i) {
                let e = match get_exec(&us[k], "expr") {
                    Some(e) => e,
                    None => return AstCheck::Mismatch,
                };
                return match check_chain(gs, 0, e, &cx) {
                    AstCheck::Verified => {
                        proof {
                            let kk = k as int;
                            assert(gs@.skip(0) =~= gs@);
                            assert(get(us@[kk], "target"@) is Some && nat_of(at(us@[kk], "target"@)) == Some(
                                i as nat,
                            ) && get(us@[kk], "expr"@) is Some && goto_chain(gs@, at(us@[kk], "expr"@), actx(cx)));
                        }
                        AstCheck::Verified
                    },
                    other => other,
                };
            },
            None => {},
        }
        k += 1;
    }
    AstCheck::Mismatch
}

/// 出力の記録が、IRの操作 `act` の出力に対応するかを確かめる（[`output_rel`]）。
fn check_output(
    d: &Json,
    act: &Json,
    states: &Vec<Vec<char>>,
    consts: &Vec<Vec<char>>,
    procs: &Vec<Vec<char>>,
    counts: &Vec<usize>,
) -> (r: AstCheck)
    ensures
        r is Verified ==> output_rel(*d, *act, strs(states@), strs(consts@), strs(procs@), nats(counts@)),
{
    proof {
        reveal_strlit("value");
        reveal_strlit("output");
        reveal_strlit("expr");
    }
    let v = match get_exec(d, "value") {
        Some(v) => v,
        None => return AstCheck::Mismatch,
    };
    let e = match get_exec(act, "output") {
        Some(o) => match get_exec(o, "expr") {
            Some(e) => e,
            None => return AstCheck::Mismatch,
        },
        None => return AstCheck::Mismatch,
    };
    let (ps, params, ls, choices) = match scope_exec(d, act) {
        Some(x) => x,
        None => return AstCheck::Mismatch,
    };
    proof {
        reveal_strlit("values");
    }
    let vn = names_in_exec(d, "values");
    let empty: Vec<Json> = Vec::new();
    let vals = match values_exec(d, &empty) {
        Some(v) => v,
        None => return AstCheck::Mismatch,
    };
    let phs = match phases_exec(d, &empty) {
        Some(v) => v,
        None => return AstCheck::Mismatch,
    };
    let (pn, pid, pp, pl) = match proc_scope_exec(d, act) {
        Some(x) => x,
        None => return AstCheck::Mismatch,
    };
    let none: Vec<Vec<char>> = Vec::new();
    let cx = Cx {
        p: &ps[0],
        states,
        consts,
        procs,
        counts,
        binds: Vec::new(),
        params: &params,
        locals: &ls,
        choices: &choices,
        post: &none,
        vnames: &vn,
        vals,
        phases: phs,
        pname: &pn,
        pid,
        pparam: &pp,
        plocals: &pl,
    };
    proof {
        assert(bounds(cx.binds@) =~= Seq::<Bound>::empty());
        assert(strs(none@) =~= Seq::<Seq<char>>::empty());
        assert(action_cx(*d, *act, strs(states@), strs(consts@), strs(procs@), nats(counts@)) == Some(actx(cx)));
    }
    check_value(v, e, &cx, None)
}

/// 操作の guard の記録が、IRの操作 `act` の guard に対応するかを確かめる（[`guard_act_rel`]）。
fn check_guard(
    d: &Json,
    act: &Json,
    states: &Vec<Vec<char>>,
    consts: &Vec<Vec<char>>,
    procs: &Vec<Vec<char>>,
    counts: &Vec<usize>,
) -> (r: AstCheck)
    ensures
        r is Verified ==> guard_act_rel(*d, *act, strs(states@), strs(consts@), strs(procs@), nats(counts@)),
{
    proof {
        reveal_strlit("guard");
        reveal_strlit("blocks");
        reveal_strlit("all");
    }
    let g = match user_guard_exec(d, act) {
        Some(g) => g,
        None => return AstCheck::Mismatch,
    };
    let bs = match get_exec(d, "blocks") {
        Some(x) => match arr_exec(x) {
            Some(bs) => bs,
            None => return AstCheck::Mismatch,
        },
        None => return AstCheck::Mismatch,
    };
    if bs.len() < 1 {
        return AstCheck::Mismatch;
    }
    let (ps, params, ls, choices) = match scope_exec(d, act) {
        Some(x) => x,
        None => return AstCheck::Mismatch,
    };
    proof {
        reveal_strlit("values");
    }
    let vn = names_in_exec(d, "values");
    let empty: Vec<Json> = Vec::new();
    let vals = match values_exec(d, &empty) {
        Some(v) => v,
        None => return AstCheck::Mismatch,
    };
    let phs = match phases_exec(d, &empty) {
        Some(v) => v,
        None => return AstCheck::Mismatch,
    };
    let (pn, pid, pp, pl) = match proc_scope_exec(d, act) {
        Some(x) => x,
        None => return AstCheck::Mismatch,
    };
    let none: Vec<Vec<char>> = Vec::new();
    let cx = Cx {
        p: &ps[0],
        states,
        consts,
        procs,
        counts,
        binds: Vec::new(),
        params: &params,
        locals: &ls,
        choices: &choices,
        post: &none,
        vnames: &vn,
        vals,
        phases: phs,
        pname: &pn,
        pid,
        pparam: &pp,
        plocals: &pl,
    };
    proof {
        assert(bounds(cx.binds@) =~= Seq::<Bound>::empty());
        assert(strs(none@) =~= Seq::<Seq<char>>::empty());
        assert(action_cx(*d, *act, strs(states@), strs(consts@), strs(procs@), nats(counts@)) == Some(actx(cx)));
    }
    if bs.len() == 1 {
        return check_gblock(&bs[0], g, &cx);
    }
    let ys = match ir_op_exec(g, "all") {
        Some(ys) => ys,
        None => return AstCheck::Mismatch,
    };
    if ys.len() != bs.len() {
        return AstCheck::Mismatch;
    }
    let mut i = 0;
    while i < bs.len()
        invariant
            i <= bs@.len(),
            ys@.len() == bs@.len(),
            forall|q: int| 0 <= q < i ==> gblock_rel(#[trigger] bs@[q], ys@[q], actx(cx)),
        decreases bs.len() - i,
    {
        match check_gblock(&bs[i], &ys[i], &cx) {
            AstCheck::Verified => {},
            other => return other,
        }
        i += 1;
    }
    AstCheck::Verified
}

/// 内部選択のドメインの記録が、IRの操作の内部選択のドメインの式に対応するかを確かめる（[`choice_rel`]）。
fn check_choice(
    d: &Json,
    act: &Json,
    states: &Vec<Vec<char>>,
    consts: &Vec<Vec<char>>,
    procs: &Vec<Vec<char>>,
    counts: &Vec<usize>,
) -> (r: AstCheck)
    ensures
        r is Verified ==> choice_rel(*d, *act, strs(states@), strs(consts@), strs(procs@), nats(counts@)),
{
    proof {
        reveal_strlit("index");
        reveal_strlit("block");
        reveal_strlit("choices");
        reveal_strlit("in");
        reveal_strlit("values");
    }
    let j: usize = match get_exec(d, "index") {
        Some(Json::Int(n)) => if 0 <= *n && *n <= 1000000 {
            *n as usize
        } else {
            return AstCheck::Mismatch;
        },
        _ => return AstCheck::Mismatch,
    };
    let cs = match get_exec(act, "choices") {
        Some(x) => match arr_exec(x) {
            Some(xs) => xs,
            None => return AstCheck::Mismatch,
        },
        None => return AstCheck::Mismatch,
    };
    if j >= cs.len() {
        return AstCheck::Mismatch;
    }
    let e = match get_exec(&cs[j], "in") {
        Some(e) => e,
        None => return AstCheck::Mismatch,
    };
    let blk = match get_exec(d, "block") {
        Some(x) => x,
        None => return AstCheck::Mismatch,
    };
    let (ps, params, ls, choices) = match scope_exec(d, act) {
        Some(x) => x,
        None => return AstCheck::Mismatch,
    };
    let vn = names_in_exec(d, "values");
    let empty: Vec<Json> = Vec::new();
    let vals = match values_exec(d, &empty) {
        Some(v) => v,
        None => return AstCheck::Mismatch,
    };
    let phs = match phases_exec(d, &empty) {
        Some(v) => v,
        None => return AstCheck::Mismatch,
    };
    let (pn, pid, pp, pl) = match proc_scope_exec(d, act) {
        Some(x) => x,
        None => return AstCheck::Mismatch,
    };
    let none: Vec<Vec<char>> = Vec::new();
    let cx = Cx {
        p: &ps[0],
        states,
        consts,
        procs,
        counts,
        binds: Vec::new(),
        params: &params,
        locals: &ls,
        choices: &choices,
        post: &none,
        vnames: &vn,
        vals,
        phases: phs,
        pname: &pn,
        pid,
        pparam: &pp,
        plocals: &pl,
    };
    proof {
        assert(bounds(cx.binds@) =~= Seq::<Bound>::empty());
        assert(strs(none@) =~= Seq::<Seq<char>>::empty());
        assert(action_cx(*d, *act, strs(states@), strs(consts@), strs(procs@), nats(counts@)) == Some(actx(cx)));
    }
    check_gblock(blk, e, &cx)
}

/// 動的ドメインの記録が、IRの操作の公開引数のドメインの式に対応するかを確かめる（[`domain_rel`]）。
fn check_domain(
    d: &Json,
    act: &Json,
    states: &Vec<Vec<char>>,
    consts: &Vec<Vec<char>>,
    procs: &Vec<Vec<char>>,
    counts: &Vec<usize>,
) -> (r: AstCheck)
    ensures
        r is Verified ==> domain_rel(*d, *act, strs(states@), strs(consts@), strs(procs@), nats(counts@)),
{
    proof {
        reveal_strlit("index");
        reveal_strlit("block");
        reveal_strlit("params");
        reveal_strlit("in");
        reveal_strlit("parameters");
        reveal_strlit("body");
        reveal_strlit("values");
    }
    let i: usize = match get_exec(d, "index") {
        Some(Json::Int(n)) => if 0 <= *n && *n <= 1000000 {
            *n as usize
        } else {
            return AstCheck::Mismatch;
        },
        _ => return AstCheck::Mismatch,
    };
    let params = match get_exec(act, "params") {
        Some(x) => match arr_exec(x) {
            Some(xs) => xs,
            None => return AstCheck::Mismatch,
        },
        None => return AstCheck::Mismatch,
    };
    if i >= params.len() {
        return AstCheck::Mismatch;
    }
    let e = match get_exec(&params[i], "in") {
        Some(e) => e,
        None => return AstCheck::Mismatch,
    };
    let blk = match get_exec(d, "block") {
        Some(x) => x,
        None => return AstCheck::Mismatch,
    };
    let (k, b) = match one_exec(blk) {
        Some(x) => x,
        None => return AstCheck::Unsupported,
    };
    if !eqk(k, "block") {
        return AstCheck::Unsupported;
    }
    let ps = match get_exec(b, "parameters") {
        Some(x) => match str_list_exec(x) {
            Some(ps) => ps,
            None => return AstCheck::Unsupported,
        },
        None => return AstCheck::Unsupported,
    };
    if ps.len() < 1 || ps.len() > i + 1 {
        return AstCheck::Unsupported;
    }
    let body = match get_exec(b, "body") {
        Some(x) => match arr_exec(x) {
            Some(xs) => xs,
            None => return AstCheck::Unsupported,
        },
        None => return AstCheck::Unsupported,
    };
    if body.len() != 1 {
        return AstCheck::Unsupported;
    }
    let vn = names_in_exec(d, "values");
    let empty: Vec<Json> = Vec::new();
    let vals = match values_exec(d, &empty) {
        Some(v) => v,
        None => return AstCheck::Mismatch,
    };
    let phs = match phases_exec(d, &empty) {
        Some(v) => v,
        None => return AstCheck::Mismatch,
    };
    let rest = tail_names(&ps);
    let none: Vec<Vec<char>> = Vec::new();
    let nothing: Vec<char> = Vec::new();
    let cx = Cx {
        p: &ps[0],
        states,
        consts,
        procs,
        counts,
        binds: Vec::new(),
        params: &rest,
        locals: &none,
        choices: &none,
        post: &none,
        vnames: &vn,
        vals,
        phases: phs,
        pname: &nothing,
        pid: 0,
        pparam: &nothing,
        plocals: &none,
    };
    proof {
        assert(bounds(cx.binds@) =~= Seq::<Bound>::empty());
        assert(strs(none@) =~= Seq::<Seq<char>>::empty());
        assert(strs(ps@)[0] == ps@[0]@);
        assert(actx(cx) == domain_cx(*d, strs(ps@), strs(states@), strs(consts@), strs(procs@), nats(counts@)));
    }
    check_ast(&body[0], e, &cx)
}

/// 遷移契約のブロックが、IRの式 `e` を表すかを確かめる（[`cblock_rel`]）。
fn check_cblock<'a>(a: &'a Json, e: &'a Json, cx: &Cx<'a>) -> (r: AstCheck)
    requires
        cx.binds@.len() == 0,
    ensures
        r is Verified ==> cblock_rel(*a, *e, actx(*cx)),
{
    proof {
        reveal_strlit("block");
        reveal_strlit("parameters");
        reveal_strlit("body");
    }
    let (k, b) = match one_exec(a) {
        Some(x) => x,
        None => return AstCheck::Unsupported,
    };
    if !eqk(k, "block") {
        return AstCheck::Unsupported;
    }
    let ps = match get_exec(b, "parameters") {
        Some(x) => match str_list_exec(x) {
            Some(ps) => ps,
            None => return AstCheck::Unsupported,
        },
        None => return AstCheck::Unsupported,
    };
    if ps.len() < 1 || ps.len() > 2 {
        return AstCheck::Unsupported;
    }
    if !fresh_exec(cx, &ps[0]) {
        return AstCheck::Unsupported;
    }
    if ps.len() == 2 && (!fresh_exec(cx, &ps[1]) || chars_eq(&ps[1], &ps[0])) {
        return AstCheck::Unsupported;
    }
    let body = match get_exec(b, "body") {
        Some(x) => match arr_exec(x) {
            Some(xs) => xs,
            None => return AstCheck::Unsupported,
        },
        None => return AstCheck::Unsupported,
    };
    if body.len() != 1 {
        return AstCheck::Unsupported;
    }
    let cp = Cx {
        p: cx.p,
        states: cx.states,
        consts: cx.consts,
        procs: cx.procs,
        counts: cx.counts,
        binds: Vec::new(),
        params: cx.params,
        locals: cx.locals,
        choices: cx.choices,
        post: &ps,
        vnames: cx.vnames,
        vals: cx.vals,
        phases: cx.phases,
        pname: cx.pname,
        pid: cx.pid,
        pparam: cx.pparam,
        plocals: cx.plocals,
    };
    proof {
        assert(bounds(cp.binds@) =~= bounds(cx.binds@));
        assert(strs(ps@)[0] == ps@[0]@);
        if ps@.len() == 2 {
            assert(strs(ps@)[1] == ps@[1]@);
        }
        assert(actx(cp) == with_post(actx(*cx), strs(ps@)));
    }
    check_ast(&body[0], e, &cp)
}

/// 遷移契約の記録が、IRの同じ名前の遷移契約に対応するかを確かめる（[`contract_rel`]）。
fn check_contract(
    d: &Json,
    Ghost(ir): Ghost<Json>,
    cons: &Vec<Json>,
    con_names: &Vec<Vec<char>>,
    acts: &Vec<Json>,
    act_names: &Vec<Vec<char>>,
    states: &Vec<Vec<char>>,
    consts: &Vec<Vec<char>>,
    procs: &Vec<Vec<char>>,
    counts: &Vec<usize>,
) -> (r: AstCheck)
    requires
        opt_arr(ir, "contracts"@) == Some(cons@),
        strs(con_names@) == names_in(ir, "contracts"@),
        opt_arr(ir, "actions"@) == Some(acts@),
        strs(act_names@) == names_in(ir, "actions"@),
        strs(states@) == names_in(ir, "states"@),
        strs(consts@) == names_in(ir, "constants"@),
    ensures
        r is Verified ==> contract_rel(*d, ir, strs(procs@), nats(counts@)),
{
    proof {
        reveal_strlit("block");
        reveal_strlit("action");
        reveal_strlit("expr");
        reveal_strlit("actions");
        reveal_strlit("contracts");
    }
    let block = match get_exec(d, "block") {
        Some(x) => x,
        None => return AstCheck::Mismatch,
    };
    let an = match get_exec(d, "action") {
        Some(x) => match str_exec(x) {
            Some(s) => s,
            None => return AstCheck::Mismatch,
        },
        None => return AstCheck::Mismatch,
    };
    let k = match index_of_exec(act_names, an) {
        Some(k) => k,
        None => return AstCheck::Mismatch,
    };
    let name = name_of_exec(d);
    let i = match index_of_exec(con_names, &name) {
        Some(i) => i,
        None => return AstCheck::Mismatch,
    };
    proof {
        assert(names_in(ir, "actions"@).len() == acts@.len());
        lemma_index_of_bound(strs(act_names@), an@);
        assert(names_in(ir, "contracts"@).len() == cons@.len());
        lemma_index_of_bound(strs(con_names@), name@);
    }
    let act = &acts[k];
    let c = &cons[i];
    match get_exec(c, "action") {
        Some(x) => match str_exec(x) {
            Some(s) => if !chars_eq(s, an) {
                return AstCheck::Mismatch;
            },
            None => return AstCheck::Mismatch,
        },
        None => return AstCheck::Mismatch,
    }
    let e = match get_exec(c, "expr") {
        Some(e) => e,
        None => return AstCheck::Mismatch,
    };
    let (ps, params, ls, choices) = match scope_exec(d, act) {
        Some(x) => x,
        None => return AstCheck::Mismatch,
    };
    proof {
        reveal_strlit("values");
    }
    let vn = names_in_exec(d, "values");
    let empty: Vec<Json> = Vec::new();
    let vals = match values_exec(d, &empty) {
        Some(v) => v,
        None => return AstCheck::Mismatch,
    };
    let phs = match phases_exec(d, &empty) {
        Some(v) => v,
        None => return AstCheck::Mismatch,
    };
    let (pn, pid, pp, pl) = match proc_scope_exec(d, act) {
        Some(x) => x,
        None => return AstCheck::Mismatch,
    };
    let none: Vec<Vec<char>> = Vec::new();
    let cx = Cx {
        p: &ps[0],
        states,
        consts,
        procs,
        counts,
        binds: Vec::new(),
        params: &params,
        locals: &ls,
        choices: &choices,
        post: &none,
        vnames: &vn,
        vals,
        phases: phs,
        pname: &pn,
        pid,
        pparam: &pp,
        plocals: &pl,
    };
    proof {
        assert(bounds(cx.binds@) =~= Seq::<Bound>::empty());
        assert(strs(none@) =~= Seq::<Seq<char>>::empty());
        assert(action_cx(*d, *act, strs(states@), strs(consts@), strs(procs@), nats(counts@)) == Some(actx(cx)));
    }
    check_cblock(block, e, &cx)
}

/// 記録の `define` の定義の列。なければ空。
pub open spec fn definitions(records: Json) -> Seq<Json> {
    match opt_arr(records, "definitions"@) {
        Some(ds) => ds,
        None => Seq::empty(),
    }
}

/// 宣言の記録 `d` の、本体の途中の代入を名前の参照に代入し、let の参照に式を代入し、定義の呼び出しを展開した
/// 記録が、IRの同じ名前の宣言に対応する（[`decl_rel`]、[`localized`]、[`let_expands`]、[`expands`]）。
pub open spec fn decl_holds(d: Json, ir: Json, procs: Seq<Seq<char>>, counts: Seq<nat>, defs: Seq<Json>) -> bool {
    exists|z: Json, y: Json, x: Json|
        #![trigger localized(d, z), let_expands(z, y), expands(y, x, defs)]
        localized(d, z) && let_expands(z, y) && expands(y, x, defs) && decl_rel(x, ir, procs, counts)
}

/// 宣言の記録の列 `{"declarations": [...]}` の要素。
pub open spec fn declarations(records: Json) -> Seq<Json> {
    match opt_arr(records, "declarations"@) {
        Some(ds) => ds,
        None => Seq::empty(),
    }
}

/// IRの列挙型の値の列（[`enum_variants`] の実行版）。
fn enum_variants_exec(ir: &Json, name: &Vec<char>) -> (r: Option<Vec<Vec<char>>>)
    ensures
        r matches Some(vs) ==> enum_variants(*ir, name@) == Some(strs(vs@)),
{
    proof {
        reveal_strlit("enums");
        reveal_strlit("variants");
    }
    let i = match index_of_exec(&names_in_exec(ir, "enums"), name) {
        Some(i) => i,
        None => return None,
    };
    let es = match present(ir, "enums") {
        Some(x) => match arr_exec(x) {
            Some(es) => es,
            None => return None,
        },
        None => return None,
    };
    if i >= es.len() {
        return None;
    }
    match get_exec(&es[i], "variants") {
        Some(v) => str_list_exec(v),
        None => None,
    }
}

/// IRの状態変数の型の列挙型の名前（[`state_enum`] の実行版）。
fn state_enum_exec<'a>(ir: &'a Json, name: &Vec<char>) -> (r: Option<&'a Vec<char>>)
    ensures
        r matches Some(t) ==> state_enum(*ir, name@) == Some(t@),
{
    proof {
        reveal_strlit("states");
        reveal_strlit("type");
        reveal_strlit("enum");
    }
    let i = match index_of_exec(&names_in_exec(ir, "states"), name) {
        Some(i) => i,
        None => return None,
    };
    let xs = match present(ir, "states") {
        Some(x) => match arr_exec(x) {
            Some(xs) => xs,
            None => return None,
        },
        None => return None,
    };
    if i >= xs.len() {
        return None;
    }
    let t = match get_exec(&xs[i], "type") {
        Some(t) => t,
        None => return None,
    };
    match one_exec(t) {
        Some((k, x)) => if eqk(k, "enum") {
            str_exec(x)
        } else {
            None
        },
        None => None,
    }
}

/// 2つの名前の列が等しいか。
fn strs_eq(a: &Vec<Vec<char>>, b: &Vec<Vec<char>>) -> (r: bool)
    ensures
        r ==> strs(a@) == strs(b@),
{
    if a.len() != b.len() {
        return false;
    }
    let mut i = 0;
    while i < a.len()
        invariant
            i <= a@.len(),
            a@.len() == b@.len(),
            forall|q: int| 0 <= q < i ==> #[trigger] a@[q]@ == b@[q]@,
        decreases a.len() - i,
    {
        if !chars_eq(&a[i], &b[i]) {
            return false;
        }
        i += 1;
    }
    proof {
        assert(strs(a@) =~= strs(b@));
    }
    true
}

/// 記録の段階の列が、IRと一致するかを確かめる（[`phase_ok`]）。
fn check_phase_ok(p: &Json, ir: &Json) -> (r: bool)
    ensures
        r ==> phase_ok(*p, *ir),
{
    proof {
        reveal_strlit("variants");
    }
    let v = match get_exec(p, "variants") {
        Some(v) => v,
        None => return false,
    };
    let vs = match str_list_exec(v) {
        Some(vs) => vs,
        None => return false,
    };
    let t = match state_enum_exec(ir, &phase_name_exec(&name_of_exec(p))) {
        Some(t) => t,
        None => return false,
    };
    match enum_variants_exec(ir, t) {
        Some(ws) => strs_eq(&ws, &vs),
        None => false,
    }
}

/// 記録のどの段階の列も、IRと一致するかを確かめる（[`phases_ok`]）。
fn check_phases(d: &Json, ir: &Json) -> (r: bool)
    ensures
        r ==> phases_ok(*d, *ir),
{
    let empty: Vec<Json> = Vec::new();
    let ps = match phases_exec(d, &empty) {
        Some(ps) => ps,
        None => return false,
    };
    let mut i = 0;
    while i < ps.len()
        invariant
            i <= ps@.len(),
            ps@ == phases_of(*d),
            forall|q: int| 0 <= q < i ==> phase_ok(#[trigger] phases_of(*d)[q], *ir),
        decreases ps.len() - i,
    {
        if !check_phase_ok(&ps[i], ir) {
            return false;
        }
        i += 1;
    }
    true
}

/// 関数のブロックの、ただ1つの式（[`fn_body`] の実行版）。
fn fn_body_exec<'a>(d: &'a Json, ps: &Vec<Vec<char>>) -> (r: Option<&'a Json>)
    ensures
        r matches Some(b) ==> fn_body(*d, strs(ps@)) == Some(*b),
{
    proof {
        reveal_strlit("body");
        reveal_strlit("block");
        reveal_strlit("parameters");
    }
    let b = match get_exec(d, "body") {
        Some(b) => b,
        None => return None,
    };
    let bb = match one_exec(b) {
        Some((k, bb)) => if eqk(k, "block") {
            bb
        } else {
            return None;
        },
        None => return None,
    };
    match get_exec(bb, "parameters") {
        Some(pj) => match str_list_exec(pj) {
            Some(qs) => if !strs_eq(&qs, ps) {
                return None;
            },
            None => return None,
        },
        None => return None,
    }
    match get_exec(bb, "body") {
        Some(body) => match arr_exec(body) {
            Some(xs) => if xs.len() == 1 {
                Some(&xs[0])
            } else {
                None
            },
            None => None,
        },
        None => None,
    }
}

/// 再帰的な定義の本体の、減少量の式と、式のブロック（[`decreases_parts`] の実行版）。
fn decreases_parts_exec(t: &Json) -> (r: Option<(&Json, &Json)>)
    ensures
        r matches Some((m, blk)) ==> decreases_parts(*t) == Some((*m, *blk)),
        r is None ==> decreases_parts(*t) is None,
{
    proof {
        reveal_strlit("call");
        reveal_strlit("receiver");
        reveal_strlit("safe_navigation");
        reveal_strlit("name");
        reveal_strlit("decreases");
        reveal_strlit("block");
        reveal_strlit("arguments");
    }
    let c = match one_exec(t) {
        Some((k, c)) => if eqk(k, "call") {
            c
        } else {
            return None;
        },
        None => return None,
    };
    if !matches!(get_exec(c, "receiver"), Some(Json::Null)) || !matches!(get_exec(c, "safe_navigation"), Some(Json::Bool(false))) {
        return None;
    }
    match get_exec(c, "name") {
        Some(n) => match str_exec(n) {
            Some(s) => if !eqk(s, "decreases") {
                return None;
            },
            None => return None,
        },
        None => return None,
    }
    let blk = match get_exec(c, "block") {
        Some(x) => x,
        None => return None,
    };
    let xs = match get_exec(c, "arguments") {
        Some(x) => match arr_exec(x) {
            Some(xs) => xs,
            None => return None,
        },
        None => return None,
    };
    if xs.len() != 1 {
        return None;
    }
    Some((&xs[0], blk))
}

/// 再帰的な定義の記録が、IRの同じ名前の関数に対応するかを確かめる（[`func_decl_rel`]）。
fn check_function(
    d: &Json,
    Ghost(ir): Ghost<Json>,
    fns: &Vec<Json>,
    fn_names: &Vec<Vec<char>>,
    consts: &Vec<Vec<char>>,
) -> (r: AstCheck)
    requires
        opt_arr(ir, "functions"@) == Some(fns@),
        strs(fn_names@) == names_in(ir, "functions"@),
        strs(consts@) == names_in(ir, "constants"@),
    ensures
        r is Verified ==> func_decl_rel(*d, ir),
{
    proof {
        reveal_strlit("functions");
        reveal_strlit("parameters");
        reveal_strlit("params");
        reveal_strlit("body");
        reveal_strlit("decreases");
    }
    let name = name_of_exec(d);
    let g = match index_of_exec(fn_names, &name) {
        Some(g) => g,
        None => return AstCheck::Mismatch,
    };
    proof {
        assert(names_in(ir, "functions"@).len() == fns@.len());
        lemma_index_of_bound(strs(fn_names@), name@);
        assert(function_of(ir, name_of(*d)) == Some(fns@[g as int]));
    }
    let f = &fns[g];
    let ps = match get_exec(d, "parameters") {
        Some(pj) => match str_list_exec(pj) {
            Some(ps) => ps,
            None => return AstCheck::Unsupported,
        },
        None => return AstCheck::Unsupported,
    };
    let fps = names_in_exec(f, "params");
    if !strs_eq(&fps, &ps) {
        return AstCheck::Mismatch;
    }
    let bd = match fn_body_exec(d, &ps) {
        Some(x) => x,
        None => return AstCheck::Unsupported,
    };
    let parts = decreases_parts_exec(bd);
    let fm = match get_exec(f, "decreases") {
        Some(x) => x,
        None => return AstCheck::Mismatch,
    };
    let fb = match get_exec(f, "body") {
        Some(x) => x,
        None => return AstCheck::Mismatch,
    };
    let mut binds: Vec<BoundExec> = Vec::new();
    let mut i = 0;
    while i < ps.len()
        invariant
            i <= ps@.len(),
            binds@.len() == i,
            forall|q: int| 0 <= q < i ==> bound_view(#[trigger] binds@[q]) == fn_bound(ps@[q]@),
        decreases ps.len() - i,
    {
        binds.push(BoundExec { name: &ps[i], process: &ps[i], id: 0, number: false, quant: true, ir: Some(&ps[i]) });
        i += 1;
    }
    proof {
        reveal_strlit("values");
    }
    let vn = names_in_exec(d, "values");
    let none: Vec<Vec<char>> = Vec::new();
    let nochars: Vec<char> = Vec::new();
    let nocounts: Vec<usize> = Vec::new();
    let novals: Vec<Json> = Vec::new();
    let vals = match values_exec(d, &novals) {
        Some(v) => v,
        None => return AstCheck::Mismatch,
    };
    let cx = Cx {
        p: &nochars,
        states: &none,
        consts,
        procs: &none,
        counts: &nocounts,
        binds,
        params: &none,
        locals: &none,
        choices: &none,
        post: &none,
        vnames: &vn,
        vals,
        phases: &novals,
        pname: &nochars,
        pid: 0,
        pparam: &nochars,
        plocals: &none,
    };
    proof {
        assert(bounds(cx.binds@) =~= strs(ps@).map_values(|p: Seq<char>| fn_bound(p)));
        assert(strs(none@) =~= Seq::<Seq<char>>::empty());
        assert(nats(nocounts@) =~= Seq::<nat>::empty());
        assert(novals@ =~= Seq::<Json>::empty());
        assert(nochars@ =~= Seq::<char>::empty());
        assert(actx(cx) == fn_cx(strs(ps@), names_in(ir, "constants"@), names_in(*d, "values"@), values_of(*d)));
    }
    match parts {
        Some((m, blk)) => {
            match check_ast(m, fm, &cx) {
                AstCheck::Verified => {},
                other => return other,
            }
            check_gblock(blk, fb, &cx)
        },
        // 減少量を省いた定義：IRの減少量は整数 0 のリテラルで、本体の式がIRの本体を表す。
        None => {
            proof {
                reveal_strlit("int");
            }
            match one_exec(fm) {
                Some((k, Json::Int(0))) if eqk(k, "int") => check_ast(bd, fb, &cx),
                _ => AstCheck::Mismatch,
            }
        },
    }
}

/// 宣言の記録の列 `ds` の中に、名前 `n` の再帰的な定義の記録がある。
pub open spec fn has_function(ds: Seq<Json>, n: Seq<char>) -> bool {
    exists|i: int| 0 <= i < ds.len() && kind_of(ds[i]) == Some("function"@) && #[trigger] name_of(ds[i]) == n
}

/// IRのどの関数にも、同じ名前の再帰的な定義の記録がある。呼び出しの対応（[`fn_call_rel`]）は名前で関数を指すので、
/// これと各記録の対応（[`func_decl_rel`]）を合わせて、呼ばれる関数がソースの再帰的な定義に対応する。
pub open spec fn funcs_covered(ds: Seq<Json>, ir: Json) -> bool {
    forall|g: int| 0 <= g < names_in(ir, "functions"@).len() ==> has_function(ds, #[trigger] names_in(ir, "functions"@)[g])
}

/// [`funcs_covered`] を確かめる。
fn check_covered(ds: &Vec<Json>, fn_names: &Vec<Vec<char>>, Ghost(ir): Ghost<Json>) -> (r: bool)
    requires
        strs(fn_names@) == names_in(ir, "functions"@),
    ensures
        r ==> funcs_covered(ds@, ir),
{
    proof {
        reveal_strlit("kind");
        reveal_strlit("function");
    }
    let mut g = 0;
    while g < fn_names.len()
        invariant
            g <= fn_names@.len(),
            strs(fn_names@) == names_in(ir, "functions"@),
            forall|q: int| 0 <= q < g ==> has_function(ds@, #[trigger] names_in(ir, "functions"@)[q]),
        decreases fn_names.len() - g,
    {
        let mut found = false;
        let mut i = 0;
        while i < ds.len() && !found
            invariant
                i <= ds@.len(),
                g < fn_names@.len(),
                found ==> has_function(ds@, fn_names@[g as int]@),
            decreases ds.len() - i,
        {
            proof {
                reveal_strlit("kind");
                reveal_strlit("function");
            }
            let is_fn = match get_exec(&ds[i], "kind") {
                Some(k) => match str_exec(k) {
                    Some(s) => eqk(s, "function"),
                    None => false,
                },
                None => false,
            };
            if is_fn && chars_eq(&name_of_exec(&ds[i]), &fn_names[g]) {
                proof {
                    assert(kind_of(ds@[i as int]) == Some("function"@));
                    assert(name_of(ds@[i as int]) == fn_names@[g as int]@);
                }
                found = true;
            }
            i += 1;
        }
        if !found {
            return false;
        }
        proof {
            assert(strs(fn_names@)[g as int] == fn_names@[g as int]@);
        }
        g += 1;
    }
    true
}

/// 宣言の記録が、IRの同じ名前の宣言に対応するかを確かめる（[`decl_rel`]）。
fn check_declaration(
    d: &Json,
    Ghost(ir): Ghost<Json>,
    invs: &Vec<Json>,
    inv_names: &Vec<Vec<char>>,
    states: &Vec<Vec<char>>,
    consts: &Vec<Vec<char>>,
    procs: &Vec<Vec<char>>,
    counts: &Vec<usize>,
    terminal: Option<&Json>,
    initial: Option<&Json>,
    acts: &Vec<Json>,
    act_names: &Vec<Vec<char>>,
    cons: &Vec<Json>,
    con_names: &Vec<Vec<char>>,
    fns: &Vec<Json>,
    fn_names: &Vec<Vec<char>>,
) -> (r: AstCheck)
    requires
        opt_arr(ir, "functions"@) == Some(fns@),
        strs(fn_names@) == names_in(ir, "functions"@),
        opt_arr(ir, "contracts"@) == Some(cons@),
        strs(con_names@) == names_in(ir, "contracts"@),
        opt_arr(ir, "invariants"@) == Some(invs@),
        opt_arr(ir, "actions"@) == Some(acts@),
        strs(act_names@) == names_in(ir, "actions"@),
        match terminal {
            Some(t) => !absent(ir, "terminal"@) && at(ir, "terminal"@) == *t,
            None => absent(ir, "terminal"@),
        },
        match initial {
            Some(t) => !absent(ir, "initial_constraint"@) && at(ir, "initial_constraint"@) == *t,
            None => absent(ir, "initial_constraint"@),
        },
        strs(inv_names@) == names_in(ir, "invariants"@),
        strs(states@) == names_in(ir, "states"@),
        strs(consts@) == names_in(ir, "constants"@),
        phases_ok(*d, ir),
    ensures
        r is Verified ==> decl_rel(*d, ir, strs(procs@), nats(counts@)),
{
    proof {
        reveal_strlit("kind");
        reveal_strlit("invariant");
        reveal_strlit("terminal");
        reveal_strlit("initial");
        reveal_strlit("wrapped");
        reveal_strlit("trigger");
        reveal_strlit("response");
        reveal_strlit("holds");
        reveal_strlit("reachable");
        reveal_strlit("not");
        reveal_strlit("implies");
        reveal_strlit("block");
        reveal_strlit("expr");
        reveal_strlit("guard");
        reveal_strlit("update");
        reveal_strlit("output");
        reveal_strlit("goto");
        reveal_strlit("domain");
        reveal_strlit("choice");
        reveal_strlit("contract");
        reveal_strlit("actions");
    }
    let kind = match get_exec(d, "kind") {
        Some(x) => match str_exec(x) {
            Some(s) => s,
            None => return AstCheck::Mismatch,
        },
        None => return AstCheck::Mismatch,
    };
    if eqk(kind, "guard") || eqk(kind, "update") || eqk(kind, "output") || eqk(kind, "goto") || eqk(kind, "domain")
        || eqk(kind, "choice") {
        let name = name_of_exec(d);
        let k = match index_of_exec(act_names, &name) {
            Some(k) => k,
            None => return AstCheck::Mismatch,
        };
        proof {
            assert(names_in(ir, "actions"@).len() == acts@.len());
            lemma_index_of_bound(strs(act_names@), name@);
            assert(action_kind(kind@));
        }
        return if eqk(kind, "guard") {
            check_guard(d, &acts[k], states, consts, procs, counts)
        } else if eqk(kind, "update") {
            check_update(d, &acts[k], states, consts, procs, counts)
        } else if eqk(kind, "goto") {
            check_goto(d, &acts[k], states, consts, procs, counts)
        } else if eqk(kind, "domain") {
            check_domain(d, &acts[k], states, consts, procs, counts)
        } else if eqk(kind, "choice") {
            check_choice(d, &acts[k], states, consts, procs, counts)
        } else {
            check_output(d, &acts[k], states, consts, procs, counts)
        };
    }
    if eqk(kind, "contract") {
        return check_contract(d, Ghost(ir), cons, con_names, acts, act_names, states, consts, procs, counts);
    }
    proof {
        reveal_strlit("function");
    }
    if eqk(kind, "function") {
        return check_function(d, Ghost(ir), fns, fn_names, consts);
    }
    let block = match get_exec(d, "block") {
        Some(x) => x,
        None => return AstCheck::Mismatch,
    };
    proof {
        reveal_strlit("values");
    }
    let vn = names_in_exec(d, "values");
    let empty: Vec<Json> = Vec::new();
    let vals = match values_exec(d, &empty) {
        Some(v) => v,
        None => return AstCheck::Mismatch,
    };
    let phs = match phases_exec(d, &empty) {
        Some(v) => v,
        None => return AstCheck::Mismatch,
    };
    if eqk(kind, "terminal") {
        return match terminal {
            Some(t) => check_block(block, t, states, consts, procs, counts, &vn, vals, phs),
            None => AstCheck::Mismatch,
        };
    }
    if eqk(kind, "initial") {
        let n: usize = match get_exec(d, "wrapped") {
            None => 0,
            Some(Json::Int(m)) => if 0 <= *m && *m <= 1000000 {
                *m as usize
            } else {
                return AstCheck::Mismatch;
            },
            Some(_) => return AstCheck::Mismatch,
        };
        proof {
            assert(wrapped_of(*d) == Some(n as nat));
        }
        return match initial {
            Some(t) => match conj_left_exec(t, n) {
                Some(e) => check_block(block, e, states, consts, procs, counts, &vn, vals, phs),
                None => AstCheck::Mismatch,
            },
            None => AstCheck::Mismatch,
        };
    }
    if eqk(kind, "trigger") || eqk(kind, "response") {
        let c = match monitor_init_exec(d, initial, Ghost(ir)) {
            Some(c) => c,
            None => return AstCheck::Mismatch,
        };
        let name = name_of_exec(d);
        let (r, t) = match monitor_parts_exec(c, &name, states) {
            Some(x) => x,
            None => return AstCheck::Mismatch,
        };
        let e = if eqk(kind, "trigger") {
            t
        } else {
            r
        };
        return check_block(block, e, states, consts, procs, counts, &vn, vals, phs);
    }
    if !eqk(kind, "invariant") && !eqk(kind, "holds") && !eqk(kind, "reachable") {
        return AstCheck::Unsupported;
    }
    let name = name_of_exec(d);
    let i = match index_of_exec(inv_names, &name) {
        Some(i) => i,
        None => return AstCheck::Mismatch,
    };
    proof {
        assert(names_in(ir, "invariants"@).len() == invs@.len());
        lemma_index_of_bound(strs(inv_names@), name@);
    }
    let expr = match get_exec(&invs[i], "expr") {
        Some(x) => x,
        None => return AstCheck::Mismatch,
    };
    if eqk(kind, "holds") {
        return match ir_op_exec(expr, "implies") {
            Some(ys) => if ys.len() == 2 {
                check_block(block, &ys[1], states, consts, procs, counts, &vn, vals, phs)
            } else {
                AstCheck::Mismatch
            },
            None => AstCheck::Mismatch,
        };
    }
    if eqk(kind, "reachable") {
        return match ir_op_exec(expr, "not") {
            Some(ys) => if ys.len() == 1 {
                check_block(block, &ys[0], states, consts, procs, counts, &vn, vals, phs)
            } else {
                AstCheck::Mismatch
            },
            None => AstCheck::Mismatch,
        };
    }
    check_block(block, expr, states, consts, procs, counts, &vn, vals, phs)
}

/// 宣言の記録の、プロセスの名前とインスタンスの数（[`proc_names`]、[`proc_counts`]）。
/// 数が0以上1000000以下の整数でなければ `None`（1以上かは [`check_procs`] が確かめる）。
fn read_instances(records: &Json) -> (r: Option<(Vec<Vec<char>>, Vec<usize>)>)
    ensures
        r matches Some((ps, cs)) ==> strs(ps@) == proc_names(*records) && nats(cs@) == proc_counts(*records) && ps@.len()
            == cs@.len() && forall|i: int| 0 <= i < cs@.len() ==> #[trigger] cs@[i] <= 1000000,
{
    proof {
        reveal_strlit("instances");
        reveal_strlit("count");
    }
    let empty: Vec<Json> = Vec::new();
    let xs = match present(records, "instances") {
        None => &empty,
        Some(x) => match arr_exec(x) {
            Some(xs) => xs,
            None => return None,
        },
    };
    proof {
        assert(instances(*records) =~= xs@);
    }
    let mut ps: Vec<Vec<char>> = Vec::new();
    let mut cs: Vec<usize> = Vec::new();
    let mut i = 0;
    while i < xs.len()
        invariant
            i <= xs@.len(),
            instances(*records) == xs@,
            ps@.len() == i,
            cs@.len() == i,
            strs(ps@) =~= xs@.take(i as int).map_values(|x: Json| name_of(x)),
            nats(cs@) =~= xs@.take(i as int).map_values(|x: Json| count_of(x)),
            forall|q: int| 0 <= q < cs@.len() ==> #[trigger] cs@[q] <= 1000000,
        decreases xs.len() - i,
    {
        proof {
            reveal_strlit("count");
        }
        let c = match get_exec(&xs[i], "count") {
            Some(Json::Int(n)) => if 0 <= *n && *n <= 1000000 {
                *n as usize
            } else {
                return None;
            },
            _ => return None,
        };
        let name = name_of_exec(&xs[i]);
        let ghost (ps0, cs0) = (ps@, cs@);
        ps.push(name);
        cs.push(c);
        proof {
            assert(xs@.take(i as int + 1) =~= xs@.take(i as int).push(xs@[i as int]));
            assert(strs(ps@) =~= strs(ps0).push(name_of(xs@[i as int])));
            assert(nats(cs@) =~= nats(cs0).push(count_of(xs@[i as int])));
            assert(xs@.take(i as int + 1).map_values(|x: Json| name_of(x)) =~= xs@.take(i as int).map_values(
                |x: Json| name_of(x),
            ).push(name_of(xs@[i as int])));
            assert(xs@.take(i as int + 1).map_values(|x: Json| count_of(x)) =~= xs@.take(i as int).map_values(
                |x: Json| count_of(x),
            ).push(count_of(xs@[i as int])));
        }
        i += 1;
    }
    proof {
        assert(xs@.take(xs@.len() as int) =~= xs@);
    }
    Some((ps, cs))
}

/// プロセスのインスタンスの数が、IRの状態変数と合うかを確かめる（[`procs_ok`]）。
fn check_procs(ps: &Vec<Vec<char>>, cs: &Vec<usize>, states: &Vec<Vec<char>>) -> (r: bool)
    requires
        ps@.len() == cs@.len(),
        forall|i: int| 0 <= i < cs@.len() ==> #[trigger] cs@[i] <= 1000000,
    ensures
        r ==> procs_ok(strs(ps@), nats(cs@), strs(states@)),
{
    let pc = pc_chars();
    let ghost procs = strs(ps@);
    let ghost counts = nats(cs@);
    let ghost sts = strs(states@);
    let mut i = 0;
    while i < ps.len()
        invariant
            i <= ps@.len(),
            ps@.len() == cs@.len(),
            pc@ == "pc"@,
            procs == strs(ps@),
            counts == nats(cs@),
            sts == strs(states@),
            forall|q: int| 0 <= q < i ==> #[trigger] counts[q] >= 1 && index_of(sts, inst_name(procs[q], counts[q], "pc"@)) is None,
            forall|q: int, j: nat| 0 <= q < i && j < counts[q] ==> index_of(sts, #[trigger] inst_name(procs[q], j, "pc"@)) is Some,
        decreases ps.len() - i,
    {
        let n = cs[i];
        if n < 1 {
            return false;
        }
        if index_of_exec(states, &inst_name_exec(&ps[i], n, &pc)).is_some() {
            return false;
        }
        let mut j = 0;
        while j < n
            invariant
                j <= n,
                n == cs@[i as int],
                i < ps@.len(),
                pc@ == "pc"@,
                procs == strs(ps@),
                sts == strs(states@),
                forall|k: nat| k < j ==> index_of(sts, #[trigger] inst_name(procs[i as int], k, "pc"@)) is Some,
            decreases n - j,
        {
            if index_of_exec(states, &inst_name_exec(&ps[i], j, &pc)).is_none() {
                return false;
            }
            j += 1;
        }
        proof {
            assert forall|q: int, k: nat| 0 <= q < i + 1 && k < counts[q] implies index_of(
                sts,
                #[trigger] inst_name(procs[q], k, "pc"@),
            ) is Some by {
                if q == i {
                    assert(counts[q] == n as nat);
                }
            }
        }
        i += 1;
    }
    true
}

/// 宣言の記録の列 `records`（`{"declarations": [{"kind", "name", "block"}, ...], "instances": [{"name", "count"}, ...]}`）
/// の各記録が、IRのJSON `ir` の同じ名前の宣言に対応するかを確かめる。結果は記録の順に並ぶ。
/// 記録の列が読めないか、プロセスのインスタンスの数がIRの状態変数と合わなければ `None`。
pub fn check_declarations(records: &Json, ir: &Json) -> (r: Option<Vec<AstCheck>>)
    ensures
        r matches Some(rs) ==> rs@.len() == declarations(*records).len() && procs_ok(
            proc_names(*records),
            proc_counts(*records),
            names_in(*ir, "states"@),
        ) && funcs_covered(declarations(*records), *ir) && forall|i: int|
            0 <= i < rs@.len() ==> (#[trigger] rs@[i] is Verified ==> decl_holds(
                declarations(*records)[i],
                *ir,
                proc_names(*records),
                proc_counts(*records),
                definitions(*records),
            )),
{
    proof {
        reveal_strlit("declarations");
        reveal_strlit("definitions");
        reveal_strlit("invariants");
        reveal_strlit("states");
        reveal_strlit("constants");
        reveal_strlit("terminal");
        reveal_strlit("initial_constraint");
        reveal_strlit("actions");
        reveal_strlit("contracts");
    }
    let ds = match present(records, "declarations") {
        Some(x) => match arr_exec(x) {
            Some(ds) => ds,
            None => return None,
        },
        None => return None,
    };
    let invs = match present(ir, "invariants") {
        Some(x) => match arr_exec(x) {
            Some(xs) => xs,
            None => return None,
        },
        None => return None,
    };
    let inv_names = names_in_exec(ir, "invariants");
    let states = names_in_exec(ir, "states");
    let consts = names_in_exec(ir, "constants");
    let terminal = present(ir, "terminal");
    let initial = present(ir, "initial_constraint");
    let none: Vec<Json> = Vec::new();
    let acts = match present(ir, "actions") {
        None => &none,
        Some(x) => match arr_exec(x) {
            Some(xs) => xs,
            None => return None,
        },
    };
    let act_names = names_in_exec(ir, "actions");
    let cons = match present(ir, "contracts") {
        None => &none,
        Some(x) => match arr_exec(x) {
            Some(xs) => xs,
            None => return None,
        },
    };
    let con_names = names_in_exec(ir, "contracts");
    proof {
        reveal_strlit("functions");
    }
    let fns = match present(ir, "functions") {
        None => &none,
        Some(x) => match arr_exec(x) {
            Some(xs) => xs,
            None => return None,
        },
    };
    let fn_names = names_in_exec(ir, "functions");
    if !check_covered(ds, &fn_names, Ghost(*ir)) {
        return None;
    }
    let (procs, counts) = match read_instances(records) {
        Some(x) => x,
        None => return None,
    };
    if !check_procs(&procs, &counts, &states) {
        return None;
    }
    let no_defs: Vec<Json> = Vec::new();
    let defs = match present(records, "definitions") {
        None => &no_defs,
        Some(x) => match arr_exec(x) {
            Some(xs) => xs,
            None => return None,
        },
    };
    let mut out: Vec<AstCheck> = Vec::new();
    let mut i = 0;
    while i < ds.len()
        invariant
            definitions(*records) == defs@,
            i <= ds@.len(),
            out@.len() == i,
            declarations(*records) == ds@,
            opt_arr(*ir, "invariants"@) == Some(invs@),
            strs(inv_names@) == names_in(*ir, "invariants"@),
            strs(states@) == names_in(*ir, "states"@),
            strs(consts@) == names_in(*ir, "constants"@),
            strs(procs@) == proc_names(*records),
            nats(counts@) == proc_counts(*records),
            match terminal {
                Some(t) => !absent(*ir, "terminal"@) && at(*ir, "terminal"@) == *t,
                None => absent(*ir, "terminal"@),
            },
            match initial {
                Some(t) => !absent(*ir, "initial_constraint"@) && at(*ir, "initial_constraint"@) == *t,
                None => absent(*ir, "initial_constraint"@),
            },
            opt_arr(*ir, "actions"@) == Some(acts@),
            strs(act_names@) == names_in(*ir, "actions"@),
            opt_arr(*ir, "contracts"@) == Some(cons@),
            strs(con_names@) == names_in(*ir, "contracts"@),
            opt_arr(*ir, "functions"@) == Some(fns@),
            strs(fn_names@) == names_in(*ir, "functions"@),
            funcs_covered(ds@, *ir),
            forall|q: int|
                0 <= q < i ==> (#[trigger] out@[q] is Verified ==> decl_holds(
                    ds@[q],
                    *ir,
                    proc_names(*records),
                    proc_counts(*records),
                    defs@,
                )),
        decreases ds.len() - i,
    {
        let r = match localize(&ds[i]) {
            Some(z) => match expand_lets(&z) {
            Some(y) => match expand_all(&y, defs) {
                Some(x) => {
                    let r = if check_phases(&x, ir) {
                        check_declaration(&x, Ghost(*ir), invs, &inv_names, &states, &consts, &procs, &counts, terminal, initial, acts, &act_names, cons, &con_names, fns, &fn_names)
                    } else {
                        AstCheck::Mismatch
                    };
                    proof {
                        if r is Verified {
                            assert(localized(ds@[i as int], z));
                            assert(let_expands(z, y));
                            assert(expands(y, x, defs@));
                        }
                    }
                    r
                },
                None => AstCheck::Unsupported,
            },
            None => AstCheck::Unsupported,
            },
            None => AstCheck::Unsupported,
        };
        out.push(r);
        i += 1;
    }
    Some(out)
}

} // verus!
