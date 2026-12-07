//! 関数の lowering。
//!
//! 関数ごとに、引数のスロットを局所変数の0から並べた位置に置き、減少量と本体を lower する。
//! 減少量は単独に評価できる Int の式に、本体は束縛の列に結果のスロットの式を続けた列にする。
//! 本体の値が戻り値の型に属することは、結果のスロットを作るときに確かめる（属さなければ `FAIL_NOT_IN_DOMAIN`）。
//!
//! lowering の文脈の中核の関数の表（`kfuncs`）は型付けにだけ使う。関数 `g` を lower するときには、
//! まだ lower していない本体を持てないので、引数と結果の型だけを持つ表（骨組み）の先頭を使う。
//! 型付けは関数の引数と結果の型だけで決まるので（[`lemma_type_sigs`]）、lower した表でも同じ型が付く。
//!
//! lower した関数の表が値の意味論での関数を表すこと（[`funcs_low`]）は、停止性と同じ (関数の番号, 減少量) の順序の帰納法で示す（[`lemma_knot`]）。

#[cfg(verus_keep_ghost)]
use crate::kernel::eval::{eval_l, eval_steps, func_env, results, Env, ErrKind};
use crate::kernel::expr_copy::copy_expr;
#[cfg(verus_keep_ghost)]
use crate::kernel::model::Type;
use crate::kernel::model::{Expr, Func, Value};
#[cfg(verus_keep_ghost)]
use crate::kernel::typing::{func_tyenv, func_wf, steps_type, type_l, ETy, TyEnv};
use crate::lower::lowering::{element, scalar_in};
use crate::model::lower_error::LowerError;
#[cfg(verus_keep_ghost)]
use crate::model::lower_spec::{funcs_low, kenv_of, lemma_frame_congr};
#[cfg(verus_keep_ghost)]
use crate::model::model_total::{consts_match, fn_ctx, fsigs, func_typed, lemma_consts_wf, lemma_sigs_wf, model_typed};
#[cfg(verus_keep_ghost)]
use crate::model::model_total::{styped_in, tys_ok};
#[cfg(verus_keep_ghost)]
use crate::model::srel::consts_rel;
#[cfg(verus_keep_ghost)]
use crate::preserve::preserve_elem::elem_lowers;
use crate::slot::block::new_block;
#[cfg(verus_keep_ghost)]
use crate::slot::expr_build::{all_pure, pure_below};
#[cfg(verus_keep_ghost)]
use crate::slot::lower_ctx::Block;
#[cfg(verus_keep_ghost)]
use crate::slot::lower_ctx::{sc_wf, shaped, Layout};
use crate::slot::lower_ctx::{Bound, Fail, LowerCtx};
#[cfg(verus_keep_ghost)]
use crate::slot::lower_types::{binds_typed, blt, cx_tok, etys, has_ty, lemma_pure_type, lemma_xetys_of};
#[cfg(verus_keep_ghost)]
use crate::slot::lower_types::{lenv, lts, sc_typed, sig_slots, tok, typed, xetys};
#[cfg(verus_keep_ghost)]
use crate::slot::members::lemma_enc_seq_sub;
#[cfg(verus_keep_ghost)]
use crate::slot::preserve::{bounds_ok, clean, closed_lowers, ctx_ok, denotes, frame_at, frame_below, fresh};
#[cfg(verus_keep_ghost)]
use crate::slot::preserve::{frame_ok, funcs_rel, lemma_weaken, prefix, ret_result, run, slot_vals};
#[cfg(verus_keep_ghost)]
use crate::slot::slot_types::{lemma_slot_tys_len, lemma_slot_tys_seq_len, lemma_slot_tys_seq_sub};
use crate::slot::slot_types::{slot_types, slot_types_list};
#[cfg(verus_keep_ghost)]
use crate::slot::slot_types::{slot_tys, slot_tys_seq};
#[cfg(verus_keep_ghost)]
use crate::slot::total::{bound_tys, cx_wf, lemma_ok_to_x, ok_s, sctx, tpre};
use crate::value::encoding::XType;
#[cfg(verus_keep_ghost)]
use crate::value::encoding::{enc_seq, lemma_enc_seq_len, lemma_models_enc, lemma_stys};
#[cfg(verus_keep_ghost)]
use crate::value::encoding::{lemma_to_xtys, member, members};
#[cfg(verus_keep_ghost)]
use crate::value::encoding::{sty, stys, to_xty, to_xtys, wf_stype, width, width_sum, xty, XTy};
use crate::value::encoding::{STy, SVal};
#[cfg(verus_keep_ghost)]
use crate::value::infer::sigs_view;
#[cfg(verus_keep_ghost)]
use crate::value::limits::{lemma_lim_small, small};
#[cfg(verus_keep_ghost)]
use crate::value::smodel::s_env;
use crate::value::smodel::SModel;
#[cfg(verus_keep_ghost)]
use crate::value::source::{eval_src, func_senv, SEnv};
use crate::value::source::{SFunc, TExpr};
use crate::value::stype_exec::{stype_width, to_xtype};
use vstd::prelude::*;

verus! {

// ---- 型付けは関数の引数と結果の型だけで決まる ----

/// 2つの関数の表は、数と、各関数の引数と結果の型が等しい。
pub open spec fn same_sigs(a: Seq<Func>, b: Seq<Func>) -> bool {
    &&& a.len() == b.len()
    &&& forall|i: int| 0 <= i < a.len() ==> (#[trigger] a[i]).params@ == b[i].params@ && a[i].rets@ == b[i].rets@
}

/// 関数の表のほかが等しい型付けの文脈。
pub open spec fn same_but_funcs(t1: TyEnv, t2: TyEnv) -> bool {
    &&& t1.enums == t2.enums
    &&& t1.st_tys == t2.st_tys
    &&& t1.arg_tys == t2.arg_tys
    &&& t1.next == t2.next
    &&& t1.out == t2.out
    &&& same_sigs(t1.funcs, t2.funcs)
}

pub proof fn lemma_type_sigs(e: Expr, t1: TyEnv, t2: TyEnv, lt: Seq<ETy>)
    requires
        same_but_funcs(t1, t2),
    ensures
        type_l(e, t1, lt) == type_l(e, t2, lt),
    decreases e,
{
    match e {
        Expr::Bin(_, a, b) | Expr::And(a, b) | Expr::Or(a, b) | Expr::Implies(a, b) => {
            lemma_type_sigs(*a, t1, t2, lt);
            lemma_type_sigs(*b, t1, t2, lt);
        },
        Expr::Not(a) | Expr::Code(a) => {
            lemma_type_sigs(*a, t1, t2, lt);
        },
        Expr::Ite(c, a, b) => {
            lemma_type_sigs(*c, t1, t2, lt);
            lemma_type_sigs(*a, t1, t2, lt);
            lemma_type_sigs(*b, t1, t2, lt);
        },
        Expr::Let(a, b) => {
            lemma_type_sigs(*a, t1, t2, lt);
            if let Some(x) = type_l(*a, t1, lt) {
                lemma_type_sigs(*b, t1, t2, lt.push(x));
            }
        },
        Expr::Forall(ty, _, _, body) | Expr::Exists(ty, _, _, body) => {
            lemma_type_sigs(*body, t1, t2, lt.push(crate::kernel::typing::ety_of(ty)));
        },
        Expr::Call(g, _, k) => {
            if g < t1.funcs.len() {
                assert(t1.funcs[g as int].params@ == t2.funcs[g as int].params@);
                assert(t1.funcs[g as int].rets@ == t2.funcs[g as int].rets@);
                lemma_type_sigs(*k, t1, t2, lt + crate::kernel::typing::etys(t1.funcs[g as int].rets@));
            }
        },
        _ => {},
    }
}

pub proof fn lemma_steps_sigs(es: Seq<Expr>, t1: TyEnv, t2: TyEnv, lt: Seq<ETy>)
    requires
        same_but_funcs(t1, t2),
    ensures
        steps_type(es, t1, lt) == steps_type(es, t2, lt),
    decreases es.len(),
{
    if es.len() > 0 {
        lemma_steps_sigs(es.drop_last(), t1, t2, lt);
        if let Some(l) = steps_type(es.drop_last(), t1, lt) {
            lemma_type_sigs(es.last(), t1, t2, l);
        }
    }
}

// ---- 本体の列の評価と型 ----

/// 本体の列の評価は、束縛の列の評価である。
pub proof fn lemma_steps_run(bs: Seq<Expr>, env: Env, ls: Seq<Value>)
    ensures
        eval_steps(bs, env, ls) == run(bs, env, ls),
{
    lemma_steps_bindings(bs, bs.len(), env, ls);
    assert(bs.take(bs.len() as int) =~= bs);
}

proof fn lemma_steps_bindings(bs: Seq<Expr>, n: nat, env: Env, ls: Seq<Value>)
    requires
        n <= bs.len(),
    ensures
        eval_steps(bs.take(n as int), env, ls) == crate::slot::preserve::eval_bindings(bs, n, env, ls),
    decreases n,
{
    if n == 0 {
        assert(bs.take(0) =~= Seq::<Expr>::empty());
    } else {
        lemma_steps_bindings(bs, (n - 1) as nat, env, ls);
        assert(bs.take(n as int).drop_last() =~= bs.take(n - 1));
        assert(bs.take(n as int).last() == bs[n - 1]);
    }
}

/// 列をつないだ評価は、前の列の評価に続けて後ろの列を評価したものである。
pub proof fn lemma_steps_concat(a: Seq<Expr>, b: Seq<Expr>, env: Env, ls: Seq<Value>)
    ensures
        eval_steps(a + b, env, ls) == match eval_steps(a, env, ls) {
            Err(x) => Err(x),
            Ok(l) => eval_steps(b, env, l),
        },
    decreases b.len(),
{
    if b.len() == 0 {
        assert(a + b =~= a);
    } else {
        lemma_steps_concat(a, b.drop_last(), env, ls);
        assert((a + b).drop_last() =~= a + b.drop_last());
        assert((a + b).last() == b.last());
    }
}

/// 純粋で評価が成功する式の列を評価すると、局所変数の後ろにその値が並ぶ。
pub proof fn lemma_steps_clean(xs: Seq<Expr>, env: Env, l: Seq<Value>)
    requires
        clean(xs, env, l),
    ensures
        eval_steps(xs, env, l) == Ok::<Seq<Value>, ErrKind>(l + slot_vals(xs, env, l)),
    decreases xs.len(),
{
    if xs.len() == 0 {
        assert(l + slot_vals(xs, env, l) =~= l);
    } else {
        let p = xs.drop_last();
        assert(clean(p, env, l)) by {
            assert forall|j: int| 0 <= j < p.len() implies pure_below(#[trigger] p[j], l.len()) && eval_l(p[j], env, l) is Ok by {
                assert(p[j] == xs[j]);
            }
        }
        lemma_steps_clean(p, env, l);
        let lp = l + slot_vals(p, env, l);
        assert(prefix(l, lp));
        let x = xs.last();
        assert(x == xs[xs.len() - 1]);
        lemma_weaken(x, env, l, lp);
        assert(lp.push(eval_l(x, env, l)->Ok_0) =~= l + slot_vals(xs, env, l));
    }
}

/// 型の付く束縛の列の型は、束縛した後の局所変数の型である。
pub proof fn lemma_steps_binds_type(outer: Seq<ETy>, binds: Seq<Expr>, t: TyEnv)
    requires
        binds_typed(outer, binds, t),
    ensures
        steps_type(binds, t, outer) == Some(lts(outer, binds, t)),
    decreases binds.len(),
{
    if binds.len() > 0 {
        let p = binds.drop_last();
        assert(binds_typed(outer, p, t)) by {
            assert forall|i: int| 0 <= i < p.len() implies #[trigger] type_l(p[i], t, lts(outer, p.take(i), t)) is Some by {
                assert(p.take(i) =~= binds.take(i));
                assert(p[i] == binds[i]);
            }
        }
        lemma_steps_binds_type(outer, p, t);
        assert(binds.take(binds.len() - 1) =~= p);
        assert(binds.last() == binds[binds.len() - 1]);
    }
}

/// 型の付く純粋な式の列の型は、局所変数の型の後ろにその型を並べたものである。
pub proof fn lemma_steps_pure_type(xs: Seq<Expr>, ys: Seq<ETy>, t: TyEnv, lt: Seq<ETy>)
    requires
        typed(xs, ys, t, lt),
        all_pure(xs, lt.len()),
    ensures
        steps_type(xs, t, lt) == Some(lt + ys),
    decreases xs.len(),
{
    if xs.len() == 0 {
        assert(lt + ys =~= lt);
    } else {
        let p = xs.drop_last();
        let q = ys.drop_last();
        assert(typed(p, q, t, lt)) by {
            assert forall|j: int| 0 <= j < p.len() implies #[trigger] has_ty(p[j], t, lt, q[j]) by {
                assert(p[j] == xs[j]);
                assert(q[j] == ys[j]);
            }
        }
        assert(all_pure(p, lt.len())) by {
            assert forall|j: int| 0 <= j < p.len() implies pure_below(#[trigger] p[j], lt.len()) by {
                assert(p[j] == xs[j]);
            }
        }
        lemma_steps_pure_type(p, q, t, lt);
        let lq = lt + q;
        let x = xs.last();
        assert(x == xs[xs.len() - 1]);
        assert(lq.take(lt.len() as int) =~= lt.take(lt.len() as int));
        lemma_pure_type(x, t, lt, lq, lt.len());
        assert(has_ty(xs[xs.len() - 1], t, lt, ys[xs.len() - 1]));
        assert(ys.last() == ys[xs.len() - 1]);
        assert(type_l(x, t, lq) == Some(ys.last()));
        assert(lq.push(ys.last()) =~= lt + ys);
    }
}

pub proof fn lemma_steps_type_concat(a: Seq<Expr>, b: Seq<Expr>, t: TyEnv, lt: Seq<ETy>)
    ensures
        steps_type(a + b, t, lt) == match steps_type(a, t, lt) {
            None => None,
            Some(l) => steps_type(b, t, l),
        },
    decreases b.len(),
{
    if b.len() == 0 {
        assert(a + b =~= a);
    } else {
        lemma_steps_type_concat(a, b.drop_last(), t, lt);
        assert((a + b).drop_last() =~= a + b.drop_last());
        assert((a + b).last() == b.last());
    }
}

// ---- 引数の束縛 ----

/// `i` 番目の引数のスロット。局所変数の、前の引数の幅の和から、その引数の幅だけ並ぶ。
pub open spec fn param_slots(ps: Seq<STy>, i: int, enums: Seq<i64>) -> Seq<Expr> {
    Seq::new(width(ps[i], enums), |j: int| Expr::Local((width_sum(ps.take(i), enums) + j) as usize))
}

/// 引数の束縛。値の意味論での局所変数 `i` は `i` 番目の引数である。
pub open spec fn params_sc(sc: Seq<Bound>, ps: Seq<STy>, enums: Seq<i64>) -> bool {
    &&& sc.len() == ps.len()
    &&& width_sum(ps, enums) < usize::MAX
    &&& forall|i: int|
        0 <= i < sc.len() ==> xty((#[trigger] sc[i]).ty) == to_xty(ps[i]) && sc[i].slots@ == param_slots(ps, i, enums)
}

/// 引数の局所変数の型。
pub open spec fn param_tys(ps: Seq<STy>, enums: Seq<i64>) -> Seq<ETy> {
    etys(slot_tys_seq(ps, enums))
}

/// 引数のスロットは、局所変数の引数の値の符号化を表す。
pub proof fn lemma_params_bound(sc: Seq<Bound>, ps: Seq<STy>, env: Env, vs: Seq<SVal>, enums: Seq<i64>)
    requires
        params_sc(sc, ps, enums),
        members(vs, ps, enums),
    ensures
        bounds_ok(sc, env, enc_seq(vs, ps, enums), vs, enums),
        enc_seq(vs, ps, enums).len() == width_sum(ps, enums),
{
    let kls = enc_seq(vs, ps, enums);
    lemma_enc_seq_len(vs, ps, enums);
    crate::slot::preserve::lemma_members(vs, ps, enums);
    assert forall|i: int| 0 <= i < sc.len() implies #[trigger] denotes(sc[i].slots@, env, kls, vs[i], xty(sc[i].ty), enums) by {
        lemma_enc_seq_sub(vs, ps, i, enums);
        let lo = width_sum(ps.take(i), enums);
        assert(lo + width(ps[i], enums) <= kls.len());
        let s = sc[i].slots@;
        assert forall|j: int| 0 <= j < s.len() implies pure_below(#[trigger] s[j], kls.len()) && eval_l(s[j], env, kls) is Ok by {
            assert(s[j] == Expr::Local((lo + j) as usize));
        }
        assert(slot_vals(s, env, kls) =~= kls.subrange(lo as int, (lo + width(ps[i], enums)) as int)) by {
            assert forall|j: int| 0 <= j < s.len() implies slot_vals(s, env, kls)[j] == kls.subrange(
                lo as int,
                (lo + width(ps[i], enums)) as int,
            )[j] by {
                assert(s[j] == Expr::Local((lo + j) as usize));
                assert(((lo + j) as usize) as int == lo + j);
            }
        }
        lemma_models_enc(vs[i], ps[i], enums);
    }
}

/// 引数のスロットは整形式で、引数の局所変数の型を持つ。
pub proof fn lemma_params_typed(sc: Seq<Bound>, ps: Seq<STy>, cx: LowerCtx)
    requires
        params_sc(sc, ps, cx.enums@),
        forall|i: int| 0 <= i < ps.len() ==> ok_s(#[trigger] ps[i], cx.enums@),
    ensures
        sc_wf(sc, width_sum(ps, cx.enums@), cx.enums@),
        sc_typed(sc, cx, param_tys(ps, cx.enums@)),
        bound_tys(sc) == to_xtys(ps),
        param_tys(ps, cx.enums@).len() == width_sum(ps, cx.enums@),
{
    let enums = cx.enums@;
    let n = width_sum(ps, enums);
    let pt = param_tys(ps, enums);
    lemma_slot_tys_seq_len(ps, enums);
    lemma_to_xtys(ps);
    assert(bound_tys(sc) =~= to_xtys(ps));
    assert forall|i: int| 0 <= i < sc.len() implies crate::slot::lower_ctx::ok_x(xty(#[trigger] sc[i].ty), enums) && shaped(
        sc[i].slots@,
        xty(sc[i].ty),
        n,
        enums,
    ) && typed(sc[i].slots@, xetys(xty(sc[i].ty), enums), lenv(cx), pt) by {
        lemma_ok_to_x(ps[i], enums);
        lemma_slot_tys_seq_sub(ps, i, enums);
        crate::value::encoding::lemma_xwidth_of(ps[i], enums);
        lemma_xetys_of(ps[i], enums);
        lemma_slot_tys_len(ps[i], enums);
        let lo = width_sum(ps.take(i), enums);
        let s = sc[i].slots@;
        assert forall|j: int| 0 <= j < s.len() implies pure_below(#[trigger] s[j], n) by {
            assert(s[j] == Expr::Local((lo + j) as usize));
        }
        assert forall|j: int| 0 <= j < s.len() implies #[trigger] has_ty(s[j], lenv(cx), pt, xetys(to_xty(ps[i]), enums)[j]) by {
            assert(s[j] == Expr::Local((lo + j) as usize));
            assert(((lo + j) as usize) as int == lo + j);
            assert(slot_tys_seq(ps, enums).subrange(lo as int, (lo + width(ps[i], enums)) as int)[j] == slot_tys_seq(ps, enums)[lo + j]);
            assert(slot_tys_seq(ps, enums)[lo + j] == slot_tys(ps[i], enums)[j]);
        }
    }
}

// ---- 関数の文脈 ----

/// 関数の減少量（`calls` が `g`）と本体（`calls` が `g + 1`）を lower する文脈。状態、操作の引数、出力を持たない。
/// 中核の関数の表は、骨組み `skel` の先頭 `calls` 個である。
pub open spec fn fn_cx_is(cx: LowerCtx, sm: SModel, cv: Seq<SVal>, calls: nat, skel: Seq<Func>) -> bool {
    &&& cx.enums@ == sm.enums@
    &&& cx.states is None
    &&& cx.args@ == Seq::<Layout>::empty()
    &&& !cx.next
    &&& cx.out is None
    &&& consts_rel(cx.consts@, cv, sm.enums@)
    &&& consts_match(sm, cx.consts@)
    &&& cx.consts@.len() == sm.consts@.len()
    &&& sigs_view(cx.funcs@) == fsigs(sm.funcs@)
    &&& cx.calls == calls
    &&& calls <= sm.funcs@.len()
    &&& skel_ok(skel, cx.funcs@, sm.enums@)
    &&& cx.kfuncs@ == skel.take(calls as int)
}

/// 骨組みの関数の引数と結果の型は、関数の型のスロットの型である。
pub open spec fn skel_ok(skel: Seq<Func>, sigs: Seq<crate::value::source::Sig>, enums: Seq<i64>) -> bool {
    &&& skel.len() == sigs.len()
    &&& forall|g: int| 0 <= g < skel.len() ==> #[trigger] sig_slots(sigs[g], skel[g], enums)
}

/// 関数の文脈は整形式で、型付けの文脈は [`fn_ctx`] である。
pub proof fn lemma_fn_ctx(sm: SModel, cv: Seq<SVal>, cx: LowerCtx, calls: nat, skel: Seq<Func>)
    requires
        model_typed(sm),
        fn_cx_is(cx, sm, cv, calls, skel),
    ensures
        cx_wf(cx),
        sctx(cx) == fn_ctx(sm, calls),
        cx_tok(cx),
{
    let enums = cx.enums@;
    lemma_consts_wf(sm, cv, cx.consts@);
    lemma_sigs_wf(sm, cx);
    assert(crate::slot::lower_ctx::layout_tys(cx.args@) =~= Seq::<STy>::empty());
    assert(slot_tys_seq(Seq::<STy>::empty(), enums) =~= Seq::<Type>::empty());
    assert forall|i: int| 0 <= i < cx.consts@.len() implies #[trigger] crate::slot::slot_types::in_slots(
        cx.consts@[i].slots@,
        slot_tys(sty(cx.consts@[i].ty), enums),
        enums,
    ) by {
        let t = sty(cx.consts@[i].ty);
        assert(ok_s(t, enums));
        lemma_lim_small(t, enums);
        crate::slot::members::lemma_member_in(cv[i], t, enums);
    }
    assert(skel.take(calls as int).len() == calls);
    assert forall|g: int| 0 <= g < calls implies #[trigger] sig_slots(cx.funcs@[g], cx.kfuncs@[g], enums) by {
        assert(cx.kfuncs@[g] == skel[g]);
    }
    assert(crate::slot::lower_ctx::layouts_at(cx.args@, crate::slot::lower_ctx::layout_tys(cx.args@), enums));
}

// ---- lower した関数の正しさ ----

/// 本体の lowering の正しさ。lower した列の評価の最後の `w` 個の値は、本体の値の符号化である。
pub open spec fn body_lowers(e: TExpr, cx: LowerCtx, sc: Seq<Bound>, d: nat, steps: Seq<Expr>, w: nat, rt: STy) -> bool {
    forall|env: Env, se: SEnv, ls: Seq<Value>, sls: Seq<SVal>|
        #[trigger] ctx_ok(cx, sc, env, se, ls, sls) && ls.len() == d ==> ret_result(
            eval_src(e, se, sls),
            match eval_steps(steps, env, ls) {
                Err(x) => Err(x),
                Ok(fl) => results(fl, w),
            },
            rt,
            se.enums,
        )
}

/// 関数 `g` を lower した中核の関数 `kf` の正しさ。`cm` と `cb` は減少量と本体を lower した文脈、`sc` は引数の束縛。
pub open spec fn func_low_at(sm: SModel, cv: Seq<SVal>, skel: Seq<Func>, g: int, kf: Func, cm: LowerCtx, cb: LowerCtx, sc: Seq<Bound>) -> bool {
    let f = sm.funcs@[g];
    let ps = stys(f.sig.params@);
    let d = width_sum(ps, sm.enums@);
    &&& fn_cx_is(cm, sm, cv, g as nat, skel)
    &&& fn_cx_is(cb, sm, cv, (g + 1) as nat, skel)
    &&& params_sc(sc, ps, sm.enums@)
    &&& kf.params@ == skel[g].params@
    &&& kf.rets@ == skel[g].rets@
    &&& closed_lowers(f.measure, cm, sc, d, XTy::Int, kf.measure)
    &&& body_lowers(f.body, cb, sc, d, kf.body@, kf.rets@.len(), sty(f.sig.ret))
}

/// lower した関数の型。減少量は Int、本体の最後の値は結果の型を持つ。
pub open spec fn func_ty_at(sm: SModel, g: int, kf: Func, cm: LowerCtx, cb: LowerCtx) -> bool {
    let ps = stys(sm.funcs@[g].sig.params@);
    let pt = param_tys(ps, sm.enums@);
    &&& has_ty(kf.measure, lenv(cm), pt, ETy::Int)
    &&& match steps_type(kf.body@, lenv(cb), pt) {
        None => false,
        Some(l) => kf.rets@.len() <= l.len() && l.subrange(l.len() - kf.rets@.len(), l.len() as int) == etys(kf.rets@),
    }
}

/// 値の意味論での、関数の外の環境。
pub open spec fn top_senv(sm: SModel, cv: Seq<SVal>) -> SEnv {
    s_env(sm, cv, Seq::empty(), Seq::empty(), Seq::empty(), None)
}

/// 枠 (g, b) の文脈の対応。前の枠での評価が対応すれば、引数を局所変数にした枠の環境は対応する。
proof fn lemma_frame_ctx(
    sm: SModel,
    cv: Seq<SVal>,
    skel: Seq<Func>,
    kfs: Seq<Func>,
    cx: LowerCtx,
    sc: Seq<Bound>,
    g: nat,
    b: nat,
    vs: Seq<SVal>,
)
    requires
        g < sm.funcs@.len(),
        kfs.len() == sm.funcs@.len(),
        fn_cx_is(cx, sm, cv, cx.calls as nat, skel),
        (cx.calls == g && b == 0) || (cx.calls == g + 1 && b > 0),
        params_sc(sc, stys(sm.funcs@[g as int].sig.params@), sm.enums@),
        members(vs, stys(sm.funcs@[g as int].sig.params@), sm.enums@),
        forall|h: nat, c: nat| h < cx.calls && frame_below(h, c, g, b) ==> #[trigger] frame_ok(kenv_of(kfs), top_senv(sm, cv), h, c),
    ensures
        ctx_ok(
            cx,
            sc,
            func_env(kenv_of(kfs), g, b),
            func_senv(top_senv(sm, cv), g, b),
            enc_seq(vs, stys(sm.funcs@[g as int].sig.params@), sm.enums@),
            vs,
        ),
        enc_seq(vs, stys(sm.funcs@[g as int].sig.params@), sm.enums@).len() == width_sum(
            stys(sm.funcs@[g as int].sig.params@),
            sm.enums@,
        ),
{
    let ps = stys(sm.funcs@[g as int].sig.params@);
    let enums = sm.enums@;
    let env0 = kenv_of(kfs);
    let se0 = top_senv(sm, cv);
    let env = func_env(env0, g, b);
    let se = func_senv(se0, g, b);
    lemma_params_bound(sc, ps, env, vs, enums);
    assert(sigs_view(cx.funcs@).len() == cx.funcs@.len());
    assert(fsigs(sm.funcs@).len() == sm.funcs@.len());
    assert(funcs_rel(cx, env, se)) by {
        reveal(funcs_rel);
        assert forall|h: int| 0 <= h < cx.calls implies stys((#[trigger] se.funcs[h]).sig.params@) == stys(cx.funcs@[h].params@)
            && sty(se.funcs[h].sig.ret) == sty(cx.funcs@[h].ret) by {
            assert(sigs_view(cx.funcs@)[h] == fsigs(sm.funcs@)[h]);
        }
        assert forall|h: nat, c: nat| h < cx.calls && frame_below(h, c, se.cur, se.bound) implies #[trigger] frame_ok(
            env,
            se,
            h,
            c,
        ) by {
            assert(frame_ok(env0, se0, h, c));
            lemma_frame_congr(env0, se0, env, se, h, c);
        }
    }
    assert(crate::slot::preserve::layouts_ok(cx.args@, se.args, env.arg_tys, env.args, enums));
}

/// lower した関数の表は、値の意味論での関数を表す。枠 (g, b) の帰納法による。
pub proof fn lemma_knot(
    sm: SModel,
    cv: Seq<SVal>,
    skel: Seq<Func>,
    kfs: Seq<Func>,
    cms: Seq<LowerCtx>,
    cbs: Seq<LowerCtx>,
    scs: Seq<Seq<Bound>>,
    g: nat,
    b: nat,
)
    requires
        kfs.len() == sm.funcs@.len(),
        cms.len() == sm.funcs@.len(),
        cbs.len() == sm.funcs@.len(),
        scs.len() == sm.funcs@.len(),
        forall|h: int| 0 <= h < sm.funcs@.len() ==> #[trigger] func_low_at(sm, cv, skel, h, kfs[h], cms[h], cbs[h], scs[h]),
        g < sm.funcs@.len(),
    ensures
        frame_ok(kenv_of(kfs), top_senv(sm, cv), g, b),
    decreases g, b,
{
    let env0 = kenv_of(kfs);
    let se0 = top_senv(sm, cv);
    let enums = sm.enums@;
    let f = sm.funcs@[g as int];
    let ps = stys(f.sig.params@);
    assert(func_low_at(sm, cv, skel, g as int, kfs[g as int], cms[g as int], cbs[g as int], scs[g as int]));
    let cm = cms[g as int];
    let cb = cbs[g as int];
    let sc = scs[g as int];
    let kf = kfs[g as int];
    assert(se0.funcs == sm.funcs@);
    assert(env0.funcs[g as int] == kf);
    assert forall|vs: Seq<SVal>| #[trigger] members(vs, stys(se0.funcs[g as int].sig.params@), se0.enums) implies frame_at(
        env0,
        se0,
        g,
        b,
        vs,
    ) by {
        let kls = enc_seq(vs, ps, enums);
        if b == 0 {
            assert forall|h: nat, c: nat| h < cm.calls && frame_below(h, c, g, b) implies #[trigger] frame_ok(env0, se0, h, c) by {
                lemma_knot(sm, cv, skel, kfs, cms, cbs, scs, h, c);
            }
            lemma_frame_ctx(sm, cv, skel, kfs, cm, sc, g, b, vs);
            assert(ctx_ok(cm, sc, func_env(env0, g, b), func_senv(se0, g, b), kls, vs));
        } else {
            assert forall|h: nat, c: nat| h < cb.calls && frame_below(h, c, g, b) implies #[trigger] frame_ok(env0, se0, h, c) by {
                lemma_knot(sm, cv, skel, kfs, cms, cbs, scs, h, c);
            }
            lemma_frame_ctx(sm, cv, skel, kfs, cb, sc, g, b, vs);
            assert(ctx_ok(cb, sc, func_env(env0, g, b), func_senv(se0, g, b), kls, vs));
        }
    }
}

/// lower した関数の表は、値の意味論での関数を表す。
pub proof fn lemma_funcs_low(
    sm: SModel,
    cv: Seq<SVal>,
    skel: Seq<Func>,
    kfs: Seq<Func>,
    cms: Seq<LowerCtx>,
    cbs: Seq<LowerCtx>,
    scs: Seq<Seq<Bound>>,
)
    requires
        kfs.len() == sm.funcs@.len(),
        cms.len() == sm.funcs@.len(),
        cbs.len() == sm.funcs@.len(),
        scs.len() == sm.funcs@.len(),
        forall|h: int| 0 <= h < sm.funcs@.len() ==> #[trigger] func_low_at(sm, cv, skel, h, kfs[h], cms[h], cbs[h], scs[h]),
    ensures
        funcs_low(sm, cv, kfs),
{
    assert forall|g: nat, b: nat| g < sm.funcs@.len() implies #[trigger] frame_ok(
        kenv_of(kfs),
        s_env(sm, cv, Seq::empty(), Seq::empty(), Seq::empty(), None),
        g,
        b,
    ) by {
        lemma_knot(sm, cv, skel, kfs, cms, cbs, scs, g, b);
    }
}

// ---- lowering ----

/// 引数の束縛と、引数のスロットの数。幅が `usize` に収まらなければ `Fail::Depth` で失敗する。
fn param_bounds(params: &Vec<crate::value::encoding::SType>, enums: &Vec<i64>) -> (r: Result<(Vec<Bound>, usize), Fail>)
    ensures
        r matches Ok((sc, d)) ==> params_sc(sc@, stys(params@), enums@) && d == width_sum(stys(params@), enums@),
        r is Err ==> r == Err::<(Vec<Bound>, usize), Fail>(Fail::Depth),
{
    let ghost ps = stys(params@);
    proof {
        lemma_stys(params@);
        assert(ps.take(0) =~= Seq::<STy>::empty());
    }
    let mut sc: Vec<Bound> = Vec::new();
    let mut off: usize = 0;
    let mut i = 0;
    while i < params.len()
        invariant
            i <= params@.len(),
            ps == stys(params@),
            ps.len() == params@.len(),
            forall|k: int| 0 <= k < params@.len() ==> #[trigger] ps[k] == sty(params@[k]),
            sc@.len() == i,
            off == width_sum(ps.take(i as int), enums@),
            forall|k: int|
                0 <= k < i ==> xty((#[trigger] sc@[k]).ty) == to_xty(ps[k]) && sc@[k].slots@ == param_slots(ps, k, enums@),
        decreases params.len() - i,
    {
        let w = match stype_width(&params[i], enums) {
            Some(w) => w,
            None => return Err(Fail::Depth),
        };
        let end = match off.checked_add(w) {
            Some(e) => e,
            None => return Err(Fail::Depth),
        };
        let mut slots: Vec<Expr> = Vec::new();
        let mut j = off;
        while j < end
            invariant
                off <= j <= end,
                slots@.len() == j - off,
                forall|q: int| 0 <= q < j - off ==> #[trigger] slots@[q] == Expr::Local((off + q) as usize),
            decreases end - j,
        {
            slots.push(Expr::Local(j));
            j += 1;
        }
        let ghost sc0 = sc@;
        sc.push(Bound { ty: to_xtype(&params[i]), slots });
        proof {
            assert(ps.take(i + 1).drop_last() =~= ps.take(i as int));
            assert(ps.take(i + 1).last() == ps[i as int]);
            assert(sc@[i as int].slots@ =~= param_slots(ps, i as int, enums@));
            assert forall|k: int| 0 <= k < i + 1 implies xty((#[trigger] sc@[k]).ty) == to_xty(ps[k]) && sc@[k].slots@
                == param_slots(ps, k, enums@) by {
                if k < i {
                    assert(sc@[k] == sc0[k]);
                }
            }
        }
        off = end;
        i += 1;
    }
    if off == usize::MAX {
        return Err(Fail::Depth);
    }
    proof {
        assert(ps.take(ps.len() as int) =~= ps);
    }
    Ok((sc, off))
}

/// 関数の表の骨組み。引数と結果の型を持ち、減少量と本体は使わない。
pub(crate) fn skeleton(fs: &Vec<SFunc>, enums: &Vec<i64>) -> (r: Vec<Func>)
    ensures
        r@.len() == fs@.len(),
        forall|g: int|
            0 <= g < fs@.len() ==> (#[trigger] r@[g]).params@ == slot_tys_seq(stys(fs@[g].sig.params@), enums@) && r@[g].rets@
                == slot_tys(sty(fs@[g].sig.ret), enums@),
{
    let mut out: Vec<Func> = Vec::new();
    let mut g = 0;
    while g < fs.len()
        invariant
            g <= fs@.len(),
            out@.len() == g,
            forall|h: int|
                0 <= h < g ==> (#[trigger] out@[h]).params@ == slot_tys_seq(stys(fs@[h].sig.params@), enums@)
                    && out@[h].rets@ == slot_tys(sty(fs@[h].sig.ret), enums@),
        decreases fs.len() - g,
    {
        let params = slot_types_list(&fs[g].sig.params, enums);
        let mut rets: Vec<crate::kernel::model::Type> = Vec::new();
        slot_types(&fs[g].sig.ret, enums, &mut rets);
        proof {
            assert(rets@ =~= slot_tys(sty(fs@[g as int].sig.ret), enums@));
        }
        out.push(Func { params, rets, measure: Expr::Const(Value::Int(0)), body: Vec::new() });
        g += 1;
    }
    out
}

/// lowering の失敗を、モデルの lowering の誤りにする。
fn lower_err(f: Fail) -> (r: LowerError)
    ensures
        f == Fail::Depth ==> r is Depth,
{
    match f {
        Fail::Depth => LowerError::Depth,
        Fail::Type => LowerError::Type,
    }
}

/// 本体の lowering の正しさ。束縛の列に結果のスロットを続けた列を評価すると、最後のスロットの値は本体の値の符号化である。
proof fn lemma_body_lowers(e: TExpr, cx: LowerCtx, sc: Seq<Bound>, b0: Block, b1: Block, xs: Seq<Expr>, rt: STy, steps: Seq<Expr>, w: nat)
    requires
        elem_lowers(e, cx, sc, b0, b1, rt, xs),
        b0.binds@.len() == 0,
        crate::slot::lower_ctx::extends(b0, b1),
        steps == b1.binds@ + xs,
        xs.len() == w,
    ensures
        body_lowers(e, cx, sc, b0.depth_s(), steps, w, rt),
{
    assert(fresh(b0, b1) =~= b1.binds@);
    assert forall|env: Env, se: SEnv, ls: Seq<Value>, sls: Seq<SVal>|
        #[trigger] ctx_ok(cx, sc, env, se, ls, sls) && ls.len() == b0.depth_s() implies ret_result(
        eval_src(e, se, sls),
        match eval_steps(steps, env, ls) {
            Err(x) => Err(x),
            Ok(fl) => results(fl, w),
        },
        rt,
        se.enums,
    ) by {
        lemma_steps_concat(b1.binds@, xs, env, ls);
        lemma_steps_run(b1.binds@, env, ls);
        match eval_src(e, se, sls) {
            Err(k) => {},
            Ok(v) => {
                if member(v, rt, se.enums) {
                    let l = run(b1.binds@, env, ls)->Ok_0;
                    lemma_steps_clean(xs, env, l);
                    let fl = l + slot_vals(xs, env, l);
                    assert(fl.subrange(fl.len() - w, fl.len() as int) =~= slot_vals(xs, env, l));
                }
            },
        }
    }
}

/// 本体の列の型。束縛の後の局所変数の型に、結果のスロットの型が続く。
proof fn lemma_body_type(cx: LowerCtx, b1: Block, xs: Seq<Expr>, rt: STy, steps: Seq<Expr>, pt: Seq<ETy>)
    requires
        binds_typed(b1.outer@, b1.binds@, lenv(cx)),
        typed(xs, etys(slot_tys(rt, cx.enums@)), lenv(cx), blt(b1, cx)),
        all_pure(xs, b1.depth_s()),
        b1.outer@ == pt,
        b1.outer@.len() == b1.base,
        steps == b1.binds@ + xs,
    ensures
        steps_type(steps, lenv(cx), pt) == Some(blt(b1, cx) + etys(slot_tys(rt, cx.enums@))),
{
    let tb = lenv(cx);
    crate::slot::lower_types::lemma_lts_len(b1.outer@, b1.binds@, tb);
    lemma_steps_type_concat(b1.binds@, xs, tb, pt);
    lemma_steps_binds_type(pt, b1.binds@, tb);
    lemma_steps_pure_type(xs, etys(slot_tys(rt, cx.enums@)), tb, blt(b1, cx));
}

/// 関数 `g` の減少量を lower する。
fn lower_measure(
    e: &TExpr,
    cx: &LowerCtx,
    sc: &mut Vec<Bound>,
    d: usize,
    Ghost(sm): Ghost<SModel>,
    Ghost(cv): Ghost<Seq<SVal>>,
    Ghost(skel): Ghost<Seq<Func>>,
    Ghost(g): Ghost<nat>,
    Ghost(ps): Ghost<Seq<STy>>,
) -> (r: Result<Expr, LowerError>)
    requires
        model_typed(sm),
        fn_cx_is(*cx, sm, cv, g, skel),
        params_sc(old(sc)@, ps, sm.enums@),
        d == width_sum(ps, sm.enums@),
        forall|i: int| 0 <= i < ps.len() ==> ok_s(#[trigger] ps[i], sm.enums@),
        styped_in(*e, fn_ctx(sm, g), to_xtys(ps), XTy::Int),
    ensures
        r is Ok ==> final(sc)@ == old(sc)@,
        r matches Ok(x) ==> closed_lowers(*e, *cx, old(sc)@, d as nat, XTy::Int, x) && has_ty(
            x,
            lenv(*cx),
            param_tys(ps, sm.enums@),
            ETy::Int,
        ),
        r matches Err(e) ==> e is Depth,
{
    proof {
        lemma_fn_ctx(sm, cv, *cx, g, skel);
        lemma_params_typed(sc@, ps, *cx);
        assert(tpre(*e, *cx, sc@, d as nat));
    }
    match scalar_in(e, cx, sc, d, Ghost(param_tys(ps, sm.enums@))) {
        Ok((XType::Int, x)) => Ok(x),
        Ok(_) => Err(LowerError::Type),
        Err(f) => Err(lower_err(f)),
    }
}

/// 関数 `g` の本体を lower する。束縛の列に結果のスロットを続けた列と、結果のスロットの数を返す。
fn lower_body(
    e: &TExpr,
    ret: &crate::value::encoding::SType,
    cx: &LowerCtx,
    sc: &mut Vec<Bound>,
    d: usize,
    Ghost(sm): Ghost<SModel>,
    Ghost(cv): Ghost<Seq<SVal>>,
    Ghost(skel): Ghost<Seq<Func>>,
    Ghost(g): Ghost<nat>,
    Ghost(ps): Ghost<Seq<STy>>,
) -> (r: Result<Vec<Expr>, LowerError>)
    requires
        model_typed(sm),
        fn_cx_is(*cx, sm, cv, g, skel),
        params_sc(old(sc)@, ps, sm.enums@),
        d == width_sum(ps, sm.enums@),
        forall|i: int| 0 <= i < ps.len() ==> ok_s(#[trigger] ps[i], sm.enums@),
        ok_s(sty(*ret), sm.enums@),
        styped_in(*e, fn_ctx(sm, g), to_xtys(ps), to_xty(sty(*ret))),
    ensures
        r is Ok ==> final(sc)@ == old(sc)@,
        r matches Ok(steps) ==> {
            let w = slot_tys(sty(*ret), sm.enums@).len();
            let pt = param_tys(ps, sm.enums@);
            &&& body_lowers(*e, *cx, old(sc)@, d as nat, steps@, w, sty(*ret))
            &&& match steps_type(steps@, lenv(*cx), pt) {
                None => false,
                Some(l) => w <= l.len() && l.subrange(l.len() - w, l.len() as int) == etys(slot_tys(sty(*ret), sm.enums@)),
            }
        },
        r matches Err(e) ==> e is Depth,
{
    let ghost enums = sm.enums@;
    let ghost rt = sty(*ret);
    let ghost pt = param_tys(ps, enums);
    let ghost sc0 = sc@;
    proof {
        lemma_fn_ctx(sm, cv, *cx, g, skel);
        lemma_params_typed(sc@, ps, *cx);
        assert(tpre(*e, *cx, sc@, d as nat));
        lemma_lim_small(rt, enums);
    }
    let mut blk = match new_block(d, Ghost(pt)) {
        Ok(b) => b,
        Err(_) => return Err(LowerError::Depth),
    };
    let ghost b0 = blk;
    proof {
        assert(blt(b0, *cx) == pt);
        assert(tok(*cx, sc@, b0));
    }
    let xs = match element(e, cx, sc, &mut blk, ret) {
        Ok(xs) => xs,
        Err(f) => return Err(lower_err(f)),
    };
    let w = match stype_width(ret, &cx.enums) {
        Some(w) => w,
        None => return Err(LowerError::Type),
    };
    if xs.len() != w {
        return Err(LowerError::Type);
    }
    let mut body: Vec<Expr> = Vec::new();
    let mut i = 0;
    while i < blk.binds.len()
        invariant
            i <= blk.binds@.len(),
            body@ == blk.binds@.take(i as int),
        decreases blk.binds.len() - i,
    {
        body.push(copy_expr(&blk.binds[i]));
        proof {
            assert(blk.binds@.take(i + 1) =~= blk.binds@.take(i as int).push(blk.binds@[i as int]));
        }
        i += 1;
    }
    proof {
        assert(blk.binds@.take(blk.binds@.len() as int) =~= blk.binds@);
        assert(blk.binds@ + xs@.take(0) =~= blk.binds@);
    }
    let mut j = 0;
    while j < xs.len()
        invariant
            j <= xs@.len(),
            body@ == blk.binds@ + xs@.take(j as int),
        decreases xs.len() - j,
    {
        body.push(copy_expr(&xs[j]));
        proof {
            assert(xs@.take(j + 1) =~= xs@.take(j as int).push(xs@[j as int]));
            assert(blk.binds@ + xs@.take(j + 1) =~= (blk.binds@ + xs@.take(j as int)).push(xs@[j as int]));
        }
        j += 1;
    }
    proof {
        let b1 = blk;
        assert(xs@.take(xs@.len() as int) =~= xs@);
        lemma_slot_tys_len(rt, enums);
        lemma_body_lowers(*e, *cx, sc0, b0, b1, xs@, rt, body@, w as nat);
        lemma_xetys_of(rt, enums);
        lemma_body_type(*cx, b1, xs@, rt, body@, pt);
        let l = blt(b1, *cx) + etys(slot_tys(rt, enums));
        assert(l.subrange(l.len() - w, l.len() as int) =~= etys(slot_tys(rt, enums)));
    }
    Ok(body)
}

/// 型の合うモデルの関数 `g` の型。
proof fn lemma_func_facts(sm: SModel, g: int)
    requires
        model_typed(sm),
        0 <= g < sm.funcs@.len(),
    ensures
        ({
            let f = sm.funcs@[g];
            let ps = stys(f.sig.params@);
            let rt = sty(f.sig.ret);
            &&& forall|i: int| 0 <= i < ps.len() ==> ok_s(#[trigger] ps[i], sm.enums@)
            &&& ok_s(rt, sm.enums@)
            &&& styped_in(f.measure, fn_ctx(sm, g as nat), to_xtys(ps), XTy::Int)
            &&& styped_in(f.body, fn_ctx(sm, (g + 1) as nat), to_xtys(ps), to_xty(rt))
        }),
{
    let f = sm.funcs@[g];
    let rt = sty(f.sig.ret);
    assert(func_typed(sm, g));
    assert(tys_ok(seq![rt], sm.enums@));
    assert(seq![rt][0] == rt);
}

/// 関数の文脈の呼べる関数の数を置き換える。
proof fn lemma_fn_cx_calls(cx0: LowerCtx, cx1: LowerCtx, sm: SModel, cv: Seq<SVal>, skel: Seq<Func>, calls: nat)
    requires
        fn_cx_is(cx0, sm, cv, cx0.calls as nat, skel),
        cx1.enums == cx0.enums,
        cx1.states == cx0.states,
        cx1.args == cx0.args,
        cx1.next == cx0.next,
        cx1.out == cx0.out,
        cx1.consts == cx0.consts,
        cx1.funcs == cx0.funcs,
        cx1.calls == calls,
        calls <= sm.funcs@.len(),
        cx1.kfuncs@ == skel.take(calls as int),
    ensures
        fn_cx_is(cx1, sm, cv, calls, skel),
{
}

/// 関数 `g` を lower する。文脈 `cx` の呼べる関数と中核の関数の表を、減少量と本体のそれぞれに合わせて置き換える。
#[verifier::spinoff_prover]
fn lower_func(
    f: &SFunc,
    g: usize,
    cx: &mut LowerCtx,
    Ghost(skel): Ghost<Seq<Func>>,
    Ghost(sm): Ghost<SModel>,
    Ghost(cv): Ghost<Seq<SVal>>,
) -> (r: Result<(Func, Ghost<(LowerCtx, LowerCtx, Seq<Bound>)>), LowerError>)
    requires
        model_typed(sm),
        g < sm.funcs@.len(),
        g < usize::MAX,
        *f == sm.funcs@[g as int],
        fn_cx_is(*old(cx), sm, cv, old(cx).calls as nat, skel),
    ensures
        fn_cx_is(*final(cx), sm, cv, final(cx).calls as nat, skel),
        r matches Ok((kf, gh)) ==> func_low_at(sm, cv, skel, g as int, kf, gh@.0, gh@.1, gh@.2) && func_ty_at(
            sm,
            g as int,
            kf,
            gh@.0,
            gh@.1,
        ),
        r matches Err(e) ==> e is Depth,
{
    let ghost ps = stys(f.sig.params@);
    let ghost rt = sty(f.sig.ret);
    let ghost enums = sm.enums@;
    proof {
        lemma_func_facts(sm, g as int);
    }
    let (mut sc, d) = match param_bounds(&f.sig.params, &cx.enums) {
        Ok(x) => x,
        Err(_) => return Err(LowerError::Depth),
    };
    let ghost sc0 = sc@;
    let ghost cx0 = *cx;
    cx.calls = g;
    cx.kfuncs = Ghost(skel.take(g as int));
    let ghost cm = *cx;
    proof {
        lemma_fn_cx_calls(cx0, cm, sm, cv, skel, g as nat);
    }
    let mx = lower_measure(&f.measure, cx, &mut sc, d, Ghost(sm), Ghost(cv), Ghost(skel), Ghost(g as nat), Ghost(ps))?;
    cx.calls = g + 1;
    cx.kfuncs = Ghost(skel.take(g + 1));
    let ghost cb = *cx;
    proof {
        lemma_fn_cx_calls(cx0, cb, sm, cv, skel, (g + 1) as nat);
    }
    let body = lower_body(&f.body, &f.sig.ret, cx, &mut sc, d, Ghost(sm), Ghost(cv), Ghost(skel), Ghost((g + 1) as nat), Ghost(ps))?;
    let params = slot_types_list(&f.sig.params, &cx.enums);
    let mut rets: Vec<crate::kernel::model::Type> = Vec::new();
    slot_types(&f.sig.ret, &cx.enums, &mut rets);
    let kf = Func { params, rets, measure: mx, body };
    proof {
        assert(rets@ =~= slot_tys(rt, enums));
        lemma_stys(f.sig.params@);
        assert(sigs_view(cx.funcs@)[g as int] == fsigs(sm.funcs@)[g as int]);
        assert(sig_slots(cx.funcs@[g as int], skel[g as int], enums));
    }
    Ok((kf, Ghost((cm, cb, sc0))))
}

/// 関数を順に lower する。lower した関数の表は、値の意味論での関数を表し、型が付く。
pub(crate) fn lower_funcs(
    sm: &SModel,
    cx: &mut LowerCtx,
    Ghost(skel): Ghost<Seq<Func>>,
    Ghost(cv): Ghost<Seq<SVal>>,
) -> (r: Result<Vec<Func>, LowerError>)
    requires
        model_typed(*sm),
        fn_cx_is(*old(cx), *sm, cv, old(cx).calls as nat, skel),
    ensures
        fn_cx_is(*final(cx), *sm, cv, final(cx).calls as nat, skel),
        r matches Ok(kfs) ==> {
            &&& funcs_low(*sm, cv, kfs@)
            &&& same_sigs(kfs@, skel)
            &&& crate::kernel::typing::funcs_wf(sm.enums@, kfs@)
        },
        r matches Err(e) ==> e is Depth,
{
    let mut kfs: Vec<Func> = Vec::new();
    let ghost mut cms: Seq<LowerCtx> = Seq::empty();
    let ghost mut cbs: Seq<LowerCtx> = Seq::empty();
    let ghost mut scs: Seq<Seq<Bound>> = Seq::empty();
    let mut g = 0;
    while g < sm.funcs.len()
        invariant
            g <= sm.funcs@.len(),
            model_typed(*sm),
            fn_cx_is(*cx, *sm, cv, cx.calls as nat, skel),
            kfs@.len() == g,
            cms.len() == g,
            cbs.len() == g,
            scs.len() == g,
            forall|h: int|
                0 <= h < g ==> #[trigger] func_low_at(*sm, cv, skel, h, kfs@[h], cms[h], cbs[h], scs[h]) && func_ty_at(
                    *sm,
                    h,
                    kfs@[h],
                    cms[h],
                    cbs[h],
                ),
        decreases sm.funcs.len() - g,
    {
        let (kf, _gh) = lower_func(&sm.funcs[g], g, cx, Ghost(skel), Ghost(*sm), Ghost(cv))?;
        proof {
            cms = cms.push(_gh@.0);
            cbs = cbs.push(_gh@.1);
            scs = scs.push(_gh@.2);
        }
        let ghost k0 = kfs@;
        kfs.push(kf);
        proof {
            assert forall|h: int| 0 <= h < g + 1 implies #[trigger] func_low_at(*sm, cv, skel, h, kfs@[h], cms[h], cbs[h], scs[h])
                && func_ty_at(*sm, h, kfs@[h], cms[h], cbs[h]) by {
                if h < g {
                    assert(kfs@[h] == k0[h]);
                }
            }
        }
        g += 1;
    }
    proof {
        lemma_funcs_low(*sm, cv, skel, kfs@, cms, cbs, scs);
        let enums = sm.enums@;
        assert(skel_ok(skel, cx.funcs@, enums));
        assert(sigs_view(cx.funcs@).len() == cx.funcs@.len());
        assert(fsigs(sm.funcs@).len() == sm.funcs@.len());
        assert(same_sigs(kfs@, skel)) by {
            assert forall|h: int| 0 <= h < kfs@.len() implies (#[trigger] kfs@[h]).params@ == skel[h].params@ && kfs@[h].rets@
                == skel[h].rets@ by {
                assert(func_low_at(*sm, cv, skel, h, kfs@[h], cms[h], cbs[h], scs[h]));
            }
        }
        assert forall|h: int| 0 <= h < kfs@.len() implies #[trigger] func_wf(enums, kfs@, h) by {
            assert(func_low_at(*sm, cv, skel, h, kfs@[h], cms[h], cbs[h], scs[h]));
            lemma_func_wf(*sm, cv, skel, kfs@, cms, cbs, scs, h);
        }
    }
    Ok(kfs)
}

/// lower した関数は整形式である。
proof fn lemma_func_wf(
    sm: SModel,
    cv: Seq<SVal>,
    skel: Seq<Func>,
    kfs: Seq<Func>,
    cms: Seq<LowerCtx>,
    cbs: Seq<LowerCtx>,
    scs: Seq<Seq<Bound>>,
    h: int,
)
    requires
        model_typed(sm),
        0 <= h < kfs.len(),
        kfs.len() == sm.funcs@.len(),
        cms.len() == kfs.len(),
        cbs.len() == kfs.len(),
        scs.len() == kfs.len(),
        same_sigs(kfs, skel),
        func_low_at(sm, cv, skel, h, kfs[h], cms[h], cbs[h], scs[h]),
        func_ty_at(sm, h, kfs[h], cms[h], cbs[h]),
    ensures
        func_wf(sm.enums@, kfs, h),
{
    let enums = sm.enums@;
    let kf = kfs[h];
    let cm = cms[h];
    let cb = cbs[h];
    let f = sm.funcs@[h];
    let ps = stys(f.sig.params@);
    let rt = sty(f.sig.ret);
    assert(func_typed(sm, h));
    assert(sigs_view(cm.funcs@).len() == cm.funcs@.len());
    assert(sigs_view(cm.funcs@)[h] == fsigs(sm.funcs@)[h]);
    assert(skel_ok(skel, cm.funcs@, enums));
    assert(sig_slots(cm.funcs@[h], skel[h], enums));
    assert(kf.params@ == slot_tys_seq(ps, enums));
    assert(kf.rets@ == slot_tys(rt, enums));
    assert(param_tys(ps, enums) =~= crate::kernel::typing::etys(kf.params@));
    assert(etys(kf.rets@) =~= crate::kernel::typing::etys(kf.rets@));
    // 引数と結果の型
    lemma_stys(f.sig.params@);
    assert forall|i: int| 0 <= i < ps.len() implies wf_stype(#[trigger] ps[i], enums) && small(ps[i]) by {
        assert(ok_s(ps[i], enums));
        lemma_lim_small(ps[i], enums);
    }
    crate::value::encoding::lemma_wf_stypes(ps, enums);
    crate::slot::equality::lemma_smalls(ps);
    crate::model::model_wf::lemma_slot_tys_seq_ok(ps, enums);
    assert(tys_ok(seq![rt], enums));
    assert(seq![rt][0] == rt);
    lemma_lim_small(rt, enums);
    crate::model::model_wf::lemma_slot_tys_ok(rt, enums);
    // 減少量と本体の型
    let empty_l: Seq<Layout> = Seq::empty();
    assert(crate::slot::lower_ctx::layout_tys(empty_l) =~= Seq::<STy>::empty());
    assert(slot_tys_seq(Seq::<STy>::empty(), enums) =~= Seq::<Type>::empty());
    let tm = func_tyenv(enums, kfs, h);
    let tb = func_tyenv(enums, kfs, h + 1);
    assert(same_sigs(lenv(cm).funcs, tm.funcs)) by {
        assert(lenv(cm).funcs == skel.take(h));
        assert forall|i: int| 0 <= i < h implies (#[trigger] skel.take(h)[i]).params@ == kfs.take(h)[i].params@ && skel.take(h)[i].rets@ == kfs.take(h)[i].rets@ by {
            assert(skel.take(h)[i] == skel[i]);
            assert(kfs.take(h)[i] == kfs[i]);
        }
    }
    assert(same_sigs(lenv(cb).funcs, tb.funcs)) by {
        assert(lenv(cb).funcs == skel.take(h + 1));
        assert forall|i: int| 0 <= i < h + 1 implies (#[trigger] skel.take(h + 1)[i]).params@ == kfs.take(h + 1)[i].params@ && skel.take(h + 1)[i].rets@ == kfs.take(h + 1)[i].rets@ by {
            assert(skel.take(h + 1)[i] == skel[i]);
            assert(kfs.take(h + 1)[i] == kfs[i]);
        }
    }
    lemma_type_sigs(kf.measure, lenv(cm), tm, param_tys(ps, enums));
    lemma_steps_sigs(kf.body@, lenv(cb), tb, param_tys(ps, enums));
}

} // verus!
