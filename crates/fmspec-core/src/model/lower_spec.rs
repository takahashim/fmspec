//! モデルの lowering の結果の性質（仕様）。lower した中核のモデルが、名前を解決したモデルのどの部分をどの文脈で lower したものか（`model_ok`、`action_at`、`contract_at` など）。証明は `model_safe` と `model_wf` にある。

#[cfg(verus_keep_ghost)]
use crate::kernel::eval::func_env;
#[cfg(verus_keep_ghost)]
use crate::kernel::eval::{eval_l, Env};
#[cfg(verus_keep_ghost)]
use crate::kernel::model::Func;
#[cfg(verus_keep_ghost)]
use crate::kernel::model::{Action, Contract, Expr, RawModel, Type};
#[cfg(verus_keep_ghost)]
use crate::model::action_lower::act_ok;
#[cfg(verus_keep_ghost)]
use crate::model::model_total::fsigs;
#[cfg(verus_keep_ghost)]
use crate::model::srel::{consts_rel, rel};
#[cfg(verus_keep_ghost)]
use crate::slot::lower_ctx::{layouts_at, Layout, LowerCtx};
#[cfg(verus_keep_ghost)]
use crate::slot::preserve::{env_rel, frame_at, frame_below, frame_ok, funcs_rel, prop_result};
#[cfg(verus_keep_ghost)]
use crate::slot::slot_types::slot_tys_seq;
#[cfg(verus_keep_ghost)]
use crate::value::encoding::stys;
#[cfg(verus_keep_ghost)]
use crate::value::encoding::{sty, wf_stypes, SType, SVal};
#[cfg(verus_keep_ghost)]
use crate::value::infer::sigs_view;
#[cfg(verus_keep_ghost)]
use crate::value::limits::smalls;
#[cfg(verus_keep_ghost)]
use crate::value::smodel::{s_arg_tys, s_env, s_init, s_state_tys, SModel, SOutput};
#[cfg(verus_keep_ghost)]
use crate::value::source::func_senv;
#[cfg(verus_keep_ghost)]
use crate::value::source::{eval_src, SEnv, TExpr};
use vstd::prelude::*;

verus! {

/// 文脈の出力の型は、操作の出力の型である。
pub open spec fn out_ty(t: Option<SType>, so: Option<SOutput>) -> bool {
    match (t, so) {
        (None, None) => true,
        (Some(t), Some(s)) => sty(t) == sty(s.ty),
        _ => false,
    }
}

/// 関数だけを持つ中核の環境。関数の評価（[`frame_ok`]）は、環境の関数の表だけで決まる。
pub open spec fn kenv_of(kf: Seq<Func>) -> Env {
    Env {
        st_tys: Seq::empty(),
        arg_tys: Seq::empty(),
        pre: Seq::empty(),
        args: Seq::empty(),
        post: Seq::empty(),
        out: None,
        funcs: kf,
        cur: 0,
        bound: 0,
    }
}

/// 中核の関数の表 `kf` は、定数の値が `cv` のモデル `sm` の関数を lower したものである。どの枠でも関数の評価が対応する。
pub open spec fn funcs_low(sm: SModel, cv: Seq<SVal>, kf: Seq<Func>) -> bool {
    &&& kf.len() == sm.funcs@.len()
    &&& forall|g: nat, b: nat| g < sm.funcs@.len() ==> #[trigger] frame_ok(kenv_of(kf), s_env(sm, cv, Seq::empty(), Seq::empty(), Seq::empty(), None), g, b)
}

/// 関数の評価の対応は、環境の関数の表と、定数、列挙型、関数の表だけで決まる。
pub proof fn lemma_frame_congr(e1: Env, s1: SEnv, e2: Env, s2: SEnv, g: nat, b: nat)
    requires
        e1.funcs == e2.funcs,
        s1.funcs == s2.funcs,
        s1.consts == s2.consts,
        s1.enums == s2.enums,
    ensures
        frame_ok(e1, s1, g, b) == frame_ok(e2, s2, g, b),
{
    assert(func_env(e1, g, b) == func_env(e2, g, b));
    assert(func_senv(s1, g, b) == func_senv(s2, g, b));
    assert(func_env(e1, g, 0) == func_env(e2, g, 0));
    assert(func_senv(s1, g, 0) == func_senv(s2, g, 0));
    assert forall|vs: Seq<SVal>| frame_at(e1, s1, g, b, vs) == frame_at(e2, s2, g, b, vs) by {}
}

/// 関数の外（枠 (関数の数, 0)）の環境で、関数の表が対応する。
pub proof fn lemma_funcs_rel(sm: SModel, cv: Seq<SVal>, cx: LowerCtx, env: Env, se: SEnv)
    requires
        sigs_view(cx.funcs@) == fsigs(sm.funcs@),
        cx.calls == sm.funcs@.len(),
        funcs_low(sm, cv, cx.kfuncs@),
        env.funcs == cx.kfuncs@,
        env.cur == env.funcs.len(),
        env.bound == 0,
        se.funcs == sm.funcs@,
        se.consts == cv,
        se.enums == sm.enums@,
        se.cur == sm.funcs@.len(),
        se.bound == 0,
    ensures
        funcs_rel(cx, env, se),
{
    reveal(funcs_rel);
    assert(sigs_view(cx.funcs@).len() == cx.funcs@.len());
    assert(fsigs(sm.funcs@).len() == sm.funcs@.len());
    assert forall|g: int| 0 <= g < cx.calls implies stys((#[trigger] se.funcs[g]).sig.params@) == stys(
        cx.funcs@[g].params@,
    ) && sty(se.funcs[g].sig.ret) == sty(cx.funcs@[g].ret) by {
        assert(sigs_view(cx.funcs@)[g] == fsigs(sm.funcs@)[g]);
    }
    assert forall|g: nat, b: nat| g < cx.calls && frame_below(g, b, se.cur, se.bound) implies #[trigger] frame_ok(
        env,
        se,
        g,
        b,
    ) by {
        assert(frame_ok(kenv_of(cx.kfuncs@), s_env(sm, cv, Seq::empty(), Seq::empty(), Seq::empty(), None), g, b));
        lemma_frame_congr(kenv_of(cx.kfuncs@), s_env(sm, cv, Seq::empty(), Seq::empty(), Seq::empty(), None), env, se, g, b);
    }
}

/// lowering の文脈 `cx` の中身。関数は、モデル `sm` のすべての関数を呼べる。
pub open spec fn ctx_is(
    cx: LowerCtx,
    sm: SModel,
    cv: Seq<SVal>,
    st: Seq<Layout>,
    la: Seq<Layout>,
    next: bool,
    so: Option<SOutput>,
) -> bool {
    let enums = sm.enums@;
    &&& cx.enums@ == enums
    &&& cx.states matches Some(s) && s@ == st
    &&& cx.args@ == la
    &&& cx.next == next
    &&& out_ty(cx.out, so)
    &&& consts_rel(cx.consts@, cv, enums)
    &&& sigs_view(cx.funcs@) == fsigs(sm.funcs@)
    &&& cx.calls == sm.funcs@.len()
    &&& funcs_low(sm, cv, cx.kfuncs@)
    &&& crate::slot::lower_types::kfuncs_match(cx)
}

/// 中核の式 `c` は、IRの式 `e` を文脈 `cx` で lower したものである。
pub open spec fn prop_low(e: TExpr, cx: LowerCtx, c: Expr) -> bool {
    forall|env: Env, se: SEnv|
        #[trigger] env_rel(cx, env, se) ==> prop_result(eval_src(e, se, Seq::empty()), eval_l(c, env, Seq::empty()))
}

/// 符号の列 `y` は、値の意味論での初期状態の1つを表す。
pub open spec fn init_src(sm: SModel, cv: Seq<SVal>, st: Seq<Layout>, tys: Seq<Type>, y: Seq<i64>) -> bool {
    exists|s: Seq<SVal>| s_init(sm, cv, s) && #[trigger] rel(st, s, tys, y, sm.enums@)
}

/// 中核の初期状態は、値の意味論での初期状態を表し、値の意味論での初期状態は、どれかの中核の初期状態に表される。
pub open spec fn init_ok(sm: SModel, cv: Seq<SVal>, m: RawModel, st: Seq<Layout>) -> bool {
    &&& forall|k: int| 0 <= k < m.inits@.len() ==> #[trigger] init_src(sm, cv, st, m.state_types@, m.inits@[k]@)
    &&& forall|s: Seq<SVal>|
        #[trigger] s_init(sm, cv, s) ==> exists|k: int|
            0 <= k < m.inits@.len() && #[trigger] rel(st, s, m.state_types@, m.inits@[k]@, sm.enums@)
}

/// 操作 `a` の lowering。文脈 `cx` は、状態 `st` と操作の引数の文脈である。
pub open spec fn action_low(sm: SModel, cv: Seq<SVal>, m: RawModel, st: Seq<Layout>, cx: LowerCtx, a: int) -> bool {
    &&& cx.kfuncs@ == m.funcs@
    &&& action_at(sm, cv, st, cx, a, m.actions@[a])
}

/// 遷移契約 `k` の lowering。文脈 `kx` は、遷移後の状態と出力も参照できる、操作の文脈である。
/// 引数の位置は、操作の lowering の文脈と同じである。
pub open spec fn contract_low(sm: SModel, cv: Seq<SVal>, m: RawModel, st: Seq<Layout>, kx: LowerCtx, k: int) -> bool {
    &&& kx.kfuncs@ == m.funcs@
    &&& contract_at(sm, cv, st, kx, k, m.contracts@[k])
}

/// 中核のモデル `m` は、定数の値が `cv` のモデル `sm` を lower したものである。
/// `st` は状態変数の位置、`cs` は操作ごとの文脈、`ks` は遷移契約ごとの文脈、`sx` は状態だけの文脈。
pub open spec fn model_ok(
    sm: SModel,
    cv: Seq<SVal>,
    m: RawModel,
    st: Seq<Layout>,
    cs: Seq<LowerCtx>,
    ks: Seq<LowerCtx>,
    sx: LowerCtx,
) -> bool {
    let enums = sm.enums@;
    let ts = s_state_tys(sm);
    &&& m.enums@ == enums
    &&& m.funcs@ == sx.kfuncs@
    &&& layouts_at(st, ts, enums)
    &&& wf_stypes(ts, enums)
    &&& smalls(ts)
    &&& m.state_types@ == slot_tys_seq(ts, enums)
    &&& init_ok(sm, cv, m, st)
    &&& m.actions@.len() == sm.actions@.len()
    &&& cs.len() == sm.actions@.len()
    &&& forall|a: int| 0 <= a < cs.len() ==> #[trigger] action_low(sm, cv, m, st, cs[a], a)
    &&& ctx_is(sx, sm, cv, st, Seq::empty(), false, None)
    &&& m.invariants@.len() == sm.invariants@.len()
    &&& forall|i: int|
        0 <= i < sm.invariants@.len() ==> #[trigger] prop_low(sm.invariants@[i], sx, m.invariants@[i])
    &&& match (sm.terminal, m.terminal) {
        (None, None) => true,
        (Some(e), Some(x)) => prop_low(e, sx, x),
        _ => false,
    }
    &&& m.contracts@.len() == sm.contracts@.len()
    &&& ks.len() == sm.contracts@.len()
    &&& forall|k: int| 0 <= k < ks.len() ==> #[trigger] contract_low(sm, cv, m, st, ks[k], k)
}

/// 操作 `a` を文脈 `cx` で lower した結果 `act` の性質。
pub open spec fn action_at(sm: SModel, cv: Seq<SVal>, st: Seq<Layout>, cx: LowerCtx, a: int, act: Action) -> bool {
    let ts = s_arg_tys(sm, a);
    &&& ctx_is(cx, sm, cv, st, cx.args@, false, None)
    &&& layouts_at(cx.args@, ts, sm.enums@)
    &&& wf_stypes(ts, sm.enums@)
    &&& smalls(ts)
    &&& act_ok(sm.actions@[a], cx, act)
}

/// 遷移契約 `k` を文脈 `kx` で lower した結果 `con` の性質。
pub open spec fn contract_at(sm: SModel, cv: Seq<SVal>, st: Seq<Layout>, kx: LowerCtx, k: int, con: Contract) -> bool {
    let a = sm.contracts@[k].action as int;
    &&& con.action == sm.contracts@[k].action
    &&& a < sm.actions@.len()
    &&& ctx_is(kx, sm, cv, st, kx.args@, true, sm.actions@[a].output)
    &&& layouts_at(kx.args@, s_arg_tys(sm, a), sm.enums@)
    &&& prop_low(sm.contracts@[k].expr, kx, con.expr)
}

} // verus!
