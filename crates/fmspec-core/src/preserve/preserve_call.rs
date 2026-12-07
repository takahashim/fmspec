//! 関数の呼び出しの lowering（[`crate::lower::lower_call`]）が意味を保存することの補題。
//!
//! 呼び出しは、引数を左から順に lower して型に属することを確かめ（[`args_ok`]）、
//! 結果のスロットごとに、引数のスロットを `let` で積んでから中核の呼び出しを評価する束縛を置く（[`call_binds`]）。
//! 中核の呼び出しの値は、呼び出しの枠より前の枠での関数の評価の対応（[`frame_ok`]）から、値の意味論での呼び出しの値の符号化になる。

#[cfg(verus_keep_ghost)]
use crate::kernel::eval::{call_l, callable, eval_l, func_env, not_decreasing, Env, ErrKind, FAIL_NOT_DECREASING};
#[cfg(verus_keep_ghost)]
use crate::kernel::model::{Expr, Value};
#[cfg(verus_keep_ghost)]
use crate::kernel::typing::{type_l, ETy, TyEnv};
#[cfg(verus_keep_ghost)]
use crate::preserve::preserve_elem::elem_lowers;
#[cfg(verus_keep_ghost)]
use crate::slot::expr_build::{all_pure, pure_below};
#[cfg(verus_keep_ghost)]
use crate::slot::lower_ctx::{extends, Block, Bound, LowerCtx};
#[cfg(verus_keep_ghost)]
use crate::slot::lower_types::{etys, has_ty, kfuncs_match, lemma_pure_type, lenv, sig_slots, typed};
#[cfg(verus_keep_ghost)]
use crate::slot::preserve::*;
#[cfg(verus_keep_ghost)]
use crate::slot::slot_types::{slot_tys, slot_tys_seq};
#[cfg(verus_keep_ghost)]
use crate::value::encoding::{enc, enc_seq, lemma_enc_len, lemma_models_enc, member, members};
#[cfg(verus_keep_ghost)]
use crate::value::encoding::{sty, stys, to_xty, width, STy, SVal};
#[cfg(verus_keep_ghost)]
use crate::value::source::{call_src, eval_args, eval_src, func_senv, s_callable, SEnv, TExpr, FAIL_NOT_IN_DOMAIN};
use vstd::prelude::*;

verus! {

// ---- 引数を積む `let` ----

/// 式の列 `xs` の値を順に局所変数に積んでから `body` を評価する式。
pub open spec fn lets(xs: Seq<Expr>, body: Expr) -> Expr
    decreases xs.len(),
{
    if xs.len() == 0 {
        body
    } else {
        lets(xs.drop_last(), Expr::Let(Box::new(xs.last()), Box::new(body)))
    }
}

/// 純粋で評価が成功する式の列を積むと、局所変数の後ろにその値が並ぶ。
pub proof fn lemma_lets_eval(xs: Seq<Expr>, body: Expr, env: Env, l: Seq<Value>)
    requires
        clean(xs, env, l),
    ensures
        eval_l(lets(xs, body), env, l) == eval_l(body, env, l + slot_vals(xs, env, l)),
    decreases xs.len(),
{
    if xs.len() == 0 {
        assert(l + slot_vals(xs, env, l) =~= l);
    } else {
        let p = xs.drop_last();
        let x = xs.last();
        let inner = Expr::Let(Box::new(x), Box::new(body));
        assert(clean(p, env, l)) by {
            assert forall|j: int| 0 <= j < p.len() implies pure_below(#[trigger] p[j], l.len()) && eval_l(p[j], env, l) is Ok by {
                assert(p[j] == xs[j]);
            }
        }
        lemma_lets_eval(p, inner, env, l);
        let lp = l + slot_vals(p, env, l);
        assert(prefix(l, lp));
        assert(x == xs[xs.len() - 1]);
        lemma_weaken(x, env, l, lp);
        let v = eval_l(x, env, l)->Ok_0;
        assert(eval_l(inner, env, lp) == eval_l(body, env, lp.push(v)));
        assert(lp.push(v) =~= l + slot_vals(xs, env, l));
    }
}

/// 型の付く純粋な式の列を積むと、局所変数の型の後ろにその型が並ぶ。
pub proof fn lemma_lets_type(xs: Seq<Expr>, ys: Seq<ETy>, body: Expr, t: TyEnv, lt: Seq<ETy>)
    requires
        typed(xs, ys, t, lt),
        all_pure(xs, lt.len()),
    ensures
        type_l(lets(xs, body), t, lt) == type_l(body, t, lt + ys),
    decreases xs.len(),
{
    if xs.len() == 0 {
        assert(lt + ys =~= lt);
    } else {
        let p = xs.drop_last();
        let q = ys.drop_last();
        let x = xs.last();
        let inner = Expr::Let(Box::new(x), Box::new(body));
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
        lemma_lets_type(p, q, inner, t, lt);
        let lq = lt + q;
        assert(x == xs[xs.len() - 1]);
        assert(pure_below(x, lt.len()));
        assert(lq.take(lt.len() as int) =~= lt.take(lt.len() as int));
        lemma_pure_type(x, t, lt, lq, lt.len());
        assert(has_ty(x, t, lt, ys[xs.len() - 1]));
        assert(lq.push(ys.last()) =~= lt + ys);
    }
}

// ---- 引数 ----

/// 引数の式の列 `es` を、`b0` の後に型 `ps` の要素として lower すると、`b1` までの束縛と、引数の符号化をつなげたスロット `out` になる。
pub open spec fn args_ok(es: Seq<TExpr>, ps: Seq<STy>, cx: LowerCtx, sc: Seq<Bound>, b0: Block, b1: Block, out: Seq<Expr>) -> bool {
    forall|env: Env, se: SEnv, ls: Seq<Value>, sls: Seq<SVal>|
        #[trigger] ctx_ok(cx, sc, env, se, ls, sls) && ls.len() == b0.depth_s() ==> match eval_args(ps, es, se, sls) {
            Err(k) => run(fresh(b0, b1), env, ls) == Err::<Seq<Value>, ErrKind>(k),
            Ok(vs) => run(fresh(b0, b1), env, ls) matches Ok(l) && l.len() == b1.depth_s() && prefix(ls, l) && ctx_ok(
                cx,
                sc,
                env,
                se,
                l,
                sls,
            ) && members(vs, ps, se.enums) && clean(out, env, l) && slot_vals(out, env, l) == enc_seq(vs, ps, se.enums),
        }
}

pub proof fn lemma_args_base(cx: LowerCtx, sc: Seq<Bound>, b: Block, out: Seq<Expr>)
    requires
        out.len() == 0,
    ensures
        args_ok(Seq::empty(), Seq::empty(), cx, sc, b, b, out),
{
    assert forall|env: Env, se: SEnv, ls: Seq<Value>, sls: Seq<SVal>|
        #[trigger] ctx_ok(cx, sc, env, se, ls, sls) && ls.len() == b.depth_s() implies match eval_args(
        Seq::empty(),
        Seq::empty(),
        se,
        sls,
    ) {
        Err(k) => run(fresh(b, b), env, ls) == Err::<Seq<Value>, ErrKind>(k),
        Ok(vs) => run(fresh(b, b), env, ls) matches Ok(l) && l.len() == b.depth_s() && prefix(ls, l) && ctx_ok(
            cx,
            sc,
            env,
            se,
            l,
            sls,
        ) && members(vs, Seq::empty(), se.enums) && clean(out, env, l) && slot_vals(out, env, l) == enc_seq(
            vs,
            Seq::empty(),
            se.enums,
        ),
    } by {
        lemma_fresh_refl(b);
        assert(run(Seq::<Expr>::empty(), env, ls) == Ok::<Seq<Value>, ErrKind>(ls));
        lemma_prefix_refl(ls);
        assert(slot_vals(out, env, ls) =~= Seq::<Value>::empty());
    }
}

/// 引数を1つ加える。
#[verifier::spinoff_prover]
pub proof fn lemma_args_step(
    es: Seq<TExpr>,
    ps: Seq<STy>,
    cx: LowerCtx,
    sc: Seq<Bound>,
    b0: Block,
    b1: Block,
    b2: Block,
    o1: Seq<Expr>,
    x: Seq<Expr>,
    out: Seq<Expr>,
)
    requires
        es.len() > 0,
        ps.len() == es.len(),
        args_ok(es.drop_last(), ps.drop_last(), cx, sc, b0, b1, o1),
        elem_lowers(es.last(), cx, sc, b1, b2, ps.last(), x),
        extends(b0, b1),
        extends(b1, b2),
        out == o1 + x,
    ensures
        args_ok(es, ps, cx, sc, b0, b2, out),
{
    assert forall|env: Env, se: SEnv, ls: Seq<Value>, sls: Seq<SVal>|
        #[trigger] ctx_ok(cx, sc, env, se, ls, sls) && ls.len() == b0.depth_s() implies match eval_args(ps, es, se, sls) {
        Err(k) => run(fresh(b0, b2), env, ls) == Err::<Seq<Value>, ErrKind>(k),
        Ok(vs) => run(fresh(b0, b2), env, ls) matches Ok(l) && l.len() == b2.depth_s() && prefix(ls, l) && ctx_ok(
            cx,
            sc,
            env,
            se,
            l,
            sls,
        ) && members(vs, ps, se.enums) && clean(out, env, l) && slot_vals(out, env, l) == enc_seq(vs, ps, se.enums),
    } by {
        lemma_run_fresh(b0, b1, b2, env, ls);
        if let Ok(vs) = eval_args(ps.drop_last(), es.drop_last(), se, sls) {
            let enums = se.enums;
            let l1 = run(fresh(b0, b1), env, ls)->Ok_0;
            assert(ctx_ok(cx, sc, env, se, l1, sls));
            if let Ok(v) = eval_src(es.last(), se, sls) {
                if member(v, ps.last(), enums) {
                    let l2 = run(fresh(b1, b2), env, l1)->Ok_0;
                    lemma_prefix_trans(ls, l1, l2);
                    lemma_clean_weaken(o1, env, l1, l2);
                    lemma_clean_concat(o1, x, env, l2);
                    let items = vs.push(v);
                    assert(items.drop_last() =~= vs);
                    assert(items.last() == v);
                    assert(vs.len() == ps.drop_last().len()) by {
                        lemma_members_len(vs, ps.drop_last(), enums);
                    }
                    assert(members(items, ps, enums));
                    assert(enc_seq(items, ps, enums) == enc_seq(vs, ps.drop_last(), enums) + enc(v, ps.last(), enums));
                    assert(slot_vals(out, env, l2) =~= enc_seq(items, ps, enums));
                }
            }
        }
    }
}

// ---- 呼び出し ----

/// 中核の呼び出しの値は、値の意味論での呼び出しの値の符号化である。引数は局所変数 `l` の後ろに積んだ、引数の値の符号化である。
#[verifier::spinoff_prover]
pub proof fn lemma_call_core(
    e: TExpr,
    cx: LowerCtx,
    env: Env,
    se: SEnv,
    g: usize,
    n: usize,
    c: Expr,
    l: Seq<Value>,
    vs: Seq<SVal>,
)
    requires
        e is Call && e->Call_0 == g,
        funcs_rel(cx, env, se),
        g < cx.calls,
        g < cx.funcs@.len(),
        members(vs, stys(cx.funcs@[g as int].params@), se.enums),
        n == enc_seq(vs, stys(cx.funcs@[g as int].params@), se.enums).len(),
    ensures
        match call_src(e, se, vs) {
            Err(x) => call_l(Expr::Call(g, n, Box::new(c)), env, l + enc_seq(vs, stys(cx.funcs@[g as int].params@), se.enums))
                == Err::<Seq<Value>, ErrKind>(x),
            Ok(v) => member(v, sty(cx.funcs@[g as int].ret), se.enums) && call_l(
                Expr::Call(g, n, Box::new(c)),
                env,
                l + enc_seq(vs, stys(cx.funcs@[g as int].params@), se.enums),
            ) == Ok::<Seq<Value>, ErrKind>(enc(v, sty(cx.funcs@[g as int].ret), se.enums)),
        },
{
    reveal(funcs_rel);
    let ps = stys(cx.funcs@[g as int].params@);
    let rt = sty(cx.funcs@[g as int].ret);
    let kls = enc_seq(vs, ps, se.enums);
    let call = Expr::Call(g, n, Box::new(c));
    let kl = l + kls;
    let f = se.funcs[g as int];
    let kf = env.funcs[g as int];
    assert(stys(f.sig.params@) == ps);
    assert(sty(f.sig.ret) == rt);
    assert(callable(env, g));
    assert(s_callable(se, g));
    let vk = kl.subrange(kl.len() - n, kl.len() as int);
    assert(vk =~= kls);
    assert(frame_below(g as nat, 0, se.cur, se.bound));
    assert(frame_ok(env, se, g as nat, 0));
    assert(frame_at(env, se, g as nat, 0, vs));
    let ms = eval_src(f.measure, func_senv(se, g as nat, 0), vs);
    let mk = eval_l(kf.measure, func_env(env, g as nat, 0), kls);
    assert(scalar_result(ms, mk, crate::value::encoding::XTy::Int, se.enums));
    match ms {
        Err(x) => {
            assert(mk == Err::<Value, ErrKind>(x));
            assert(call_l(call, env, kl) == Err::<Seq<Value>, ErrKind>(x));
            assert(call_src(e, se, vs) == Err::<SVal, ErrKind>(x));
        },
        Ok(SVal::Int(m)) => {
            assert(mk == Ok::<Value, ErrKind>(Value::Int(m)));
            if m < 0 || (g == se.cur && m + 1 >= se.bound) {
                assert(not_decreasing(env, g, m));
                assert(call_l(call, env, kl) == Err::<Seq<Value>, ErrKind>(ErrKind::Failed(FAIL_NOT_DECREASING)));
                assert(call_src(e, se, vs) == Err::<SVal, ErrKind>(ErrKind::Failed(FAIL_NOT_DECREASING)));
            } else {
                assert(!not_decreasing(env, g, m));
                let b = (m + 1) as nat;
                assert(frame_below(g as nat, b, se.cur, se.bound));
                assert(frame_ok(env, se, g as nat, b));
                assert(frame_at(env, se, g as nat, b, vs));
                let bs = eval_src(f.body, func_senv(se, g as nat, b), vs);
                let bk = match crate::kernel::eval::eval_steps(kf.body@, func_env(env, g as nat, b), kls) {
                    Err(x) => Err(x),
                    Ok(fl) => crate::kernel::eval::results(fl, kf.rets@.len()),
                };
                assert(ret_result(bs, bk, rt, se.enums));
                assert(call_l(call, env, kl) == bk);
                match bs {
                    Err(x) => {
                        assert(call_src(e, se, vs) == Err::<SVal, ErrKind>(x));
                    },
                    Ok(v) => {
                        if member(v, rt, se.enums) {
                            assert(call_src(e, se, vs) == Ok::<SVal, ErrKind>(v));
                        } else {
                            assert(call_src(e, se, vs) == Err::<SVal, ErrKind>(ErrKind::Failed(FAIL_NOT_IN_DOMAIN)));
                        }
                    },
                }
            }
        },
        Ok(v) => {
            assert(!crate::value::encoding::models(seq![mk->Ok_0], v, crate::value::encoding::XTy::Int, se.enums));
        },
    }
}

/// 呼び出しの `j` 番目の結果を取り出す続きの式。結果がなければ（`w` が0）、値を使わない定数にする。
pub open spec fn call_cont(d: nat, n: nat, j: nat, w: nat) -> Expr {
    if j < w {
        Expr::Local((d + j + n + j) as usize)
    } else {
        Expr::Const(Value::Int(0))
    }
}

/// 深さ `d + j` で評価する、`j` 番目の結果の束縛。引数のスロット `xs` を積んでから呼ぶ。
pub open spec fn call_bind(xs: Seq<Expr>, g: usize, d: nat, j: nat, w: nat) -> Expr {
    lets(xs, Expr::Call(g, xs.len() as usize, Box::new(call_cont(d, xs.len(), j, w))))
}

/// 結果の束縛の列。
pub open spec fn call_binds(xs: Seq<Expr>, g: usize, d: nat, w: nat, k: nat) -> Seq<Expr> {
    Seq::new(k, |j: int| call_bind(xs, g, d, j as nat, w))
}

/// 結果の束縛を `k` 個評価する。
#[verifier::spinoff_prover]
pub proof fn lemma_call_binds(
    e: TExpr,
    cx: LowerCtx,
    env: Env,
    se: SEnv,
    g: usize,
    xs: Seq<Expr>,
    d: nat,
    w: nat,
    k: nat,
    l: Seq<Value>,
    vs: Seq<SVal>,
)
    requires
        e is Call && e->Call_0 == g,
        funcs_rel(cx, env, se),
        g < cx.calls,
        g < cx.funcs@.len(),
        members(vs, stys(cx.funcs@[g as int].params@), se.enums),
        xs.len() < usize::MAX,
        d + xs.len() + 2 * k < usize::MAX,
        l.len() == d,
        clean(xs, env, l),
        slot_vals(xs, env, l) == enc_seq(vs, stys(cx.funcs@[g as int].params@), se.enums),
        w == enc(call_src(e, se, vs)->Ok_0, sty(cx.funcs@[g as int].ret), se.enums).len() || call_src(e, se, vs) is Err,
    ensures
        match call_src(e, se, vs) {
            Err(x) => k > 0 ==> run(call_binds(xs, g, d, w, k), env, l) == Err::<Seq<Value>, ErrKind>(x),
            Ok(v) => run(call_binds(xs, g, d, w, k), env, l) matches Ok(lk) && lk.len() == d + k && prefix(l, lk)
                && forall|j: int| 0 <= j < k && j < w ==> #[trigger] lk[d + j] == enc(v, sty(cx.funcs@[g as int].ret), se.enums)[j],
        },
    decreases k,
{
    let rt = sty(cx.funcs@[g as int].ret);
    if k == 0 {
        assert(call_binds(xs, g, d, w, 0) =~= Seq::<Expr>::empty());
        lemma_prefix_refl(l);
    } else {
        let j = (k - 1) as nat;
        lemma_call_binds(e, cx, env, se, g, xs, d, w, j, l, vs);
        let x = call_bind(xs, g, d, j, w);
        assert(call_binds(xs, g, d, w, k) =~= call_binds(xs, g, d, w, j).push(x));
        lemma_run_push(call_binds(xs, g, d, w, j), x, env, l);
        let r = run(call_binds(xs, g, d, w, j), env, l);
        if r is Ok {
            let lj = r->Ok_0;
            lemma_run_len(call_binds(xs, g, d, w, j), env, l);
            lemma_clean_weaken(xs, env, l, lj);
            let n = xs.len();
            let cont = call_cont(d, n, j, w);
            let call = Expr::Call(g, n as usize, Box::new(cont));
            lemma_lets_eval(xs, call, env, lj);
            let kls = enc_seq(vs, stys(cx.funcs@[g as int].params@), se.enums);
            assert(slot_vals(xs, env, lj) == kls);
            assert(xs.len() == slot_vals(xs, env, lj).len());
            lemma_call_core(e, cx, env, se, g, n as usize, cont, lj, vs);
            let kl = lj + kls;
            match call_src(e, se, vs) {
                Ok(v) => {
                    let rs = enc(v, rt, se.enums);
                    assert(eval_l(call, env, kl) == eval_l(cont, env, kl + rs));
                    let val = eval_l(cont, env, kl + rs)->Ok_0;
                    if j < w {
                        assert(((d + j + n + j) as usize) as int == d + j + n + j);
                        assert(kl.len() == d + j + n);
                        assert((kl + rs)[(d + j + n + j) as int] == rs[j as int]);
                        assert(val == rs[j as int]);
                    }
                    let lk = lj.push(val);
                    assert(run(call_binds(xs, g, d, w, k), env, l) == Ok::<Seq<Value>, ErrKind>(lk));
                    assert forall|i: int| 0 <= i < k && i < w implies #[trigger] lk[d + i] == rs[i] by {
                        if i < j {
                            assert(lk[d + i] == lj[d + i]);
                        }
                    }
                    lemma_prefix_trans(l, lj, lk);
                },
                Err(x) => {
                    assert(eval_l(call, env, kl) == Err::<Value, ErrKind>(x));
                },
            }
        }
    }
}

/// 結果の束縛の型は、結果のスロットの型である。
pub proof fn lemma_call_bind_type(xs: Seq<Expr>, g: usize, d: nat, j: nat, w: nat, cx: LowerCtx, lt: Seq<ETy>)
    requires
        kfuncs_match(cx),
        g < cx.calls,
        typed(xs, etys(slot_tys_seq(stys(cx.funcs@[g as int].params@), cx.enums@)), lenv(cx), lt),
        all_pure(xs, lt.len()),
        lt.len() == d + j,
        xs.len() < usize::MAX,
        d + j + xs.len() + j < usize::MAX,
        w == slot_tys(sty(cx.funcs@[g as int].ret), cx.enums@).len(),
    ensures
        type_l(call_bind(xs, g, d, j, w), lenv(cx), lt) == Some(
            if j < w {
                etys(slot_tys(sty(cx.funcs@[g as int].ret), cx.enums@))[j as int]
            } else {
                ETy::Int
            },
        ),
{
    let t = lenv(cx);
    let ps = etys(slot_tys_seq(stys(cx.funcs@[g as int].params@), cx.enums@));
    let rs = etys(slot_tys(sty(cx.funcs@[g as int].ret), cx.enums@));
    let n = xs.len();
    let cont = call_cont(d, n, j, w);
    let call = Expr::Call(g, n as usize, Box::new(cont));
    lemma_lets_type(xs, ps, call, t, lt);
    let l2 = lt + ps;
    assert(sig_slots(cx.funcs@[g as int], cx.kfuncs@[g as int], cx.enums@));
    assert(t.funcs[g as int] == cx.kfuncs@[g as int]);
    assert((n as usize) as int == n);
    assert(ps.len() == n);
    assert(l2.subrange(l2.len() - (n as usize), l2.len() as int) =~= ps);
    assert(t.funcs.len() == cx.calls);
    assert(etys(t.funcs[g as int].params@) == ps);
    assert(etys(t.funcs[g as int].rets@) == rs);
    assert(g < t.funcs.len());
    assert((n as usize) <= l2.len());
    assert(l2.subrange(l2.len() - (n as usize), l2.len() as int) == etys(t.funcs[g as int].params@));
    assert(crate::kernel::typing::etys(t.funcs[g as int].params@) =~= etys(t.funcs[g as int].params@));
    assert(crate::kernel::typing::etys(t.funcs[g as int].rets@) =~= etys(t.funcs[g as int].rets@));
    assert(type_l(call, t, l2) == type_l(cont, t, l2 + etys(t.funcs[g as int].rets@)));
    assert(type_l(call, t, l2) == type_l(cont, t, l2 + rs));
    if j < w {
        assert(((d + j + n + j) as usize) as int == d + j + n + j);
        assert((l2 + rs)[(d + j + n + j) as int] == rs[j as int]);
    }
}

/// 呼び出しの lowering の正しさ。引数を `b0` から `b1` までに lower し、`b1` から `b2` までに結果の束縛を置く。
#[verifier::spinoff_prover]
pub proof fn lemma_call_lowers(
    e: TExpr,
    cx: LowerCtx,
    sc: Seq<Bound>,
    b0: Block,
    b1: Block,
    b2: Block,
    out: Seq<Expr>,
    g: usize,
    w: nat,
    k: nat,
    res: Seq<Expr>,
)
    requires
        e is Call && e->Call_0 == g,
        g < cx.calls,
        g < cx.funcs@.len(),
        args_ok(e->Call_1@, stys(cx.funcs@[g as int].params@), cx, sc, b0, b1, out),
        extends(b0, b1),
        extends(b1, b2),
        fresh(b1, b2) == call_binds(out, g, b1.depth_s(), w, k),
        k >= 1,
        w <= k,
        w == width(sty(cx.funcs@[g as int].ret), cx.enums@),
        out.len() < usize::MAX,
        b1.depth_s() + out.len() + 2 * k < usize::MAX,
        res == Seq::new(w, |j: int| Expr::Local((b1.depth_s() + j) as usize)),
    ensures
        lowers(e, cx, sc, b0, b2, to_xty(sty(cx.funcs@[g as int].ret)), res),
{
    let ps = stys(cx.funcs@[g as int].params@);
    let rt = sty(cx.funcs@[g as int].ret);
    let d = b1.depth_s();
    assert forall|env: Env, se: SEnv, ls: Seq<Value>, sls: Seq<SVal>|
        #[trigger] ctx_ok(cx, sc, env, se, ls, sls) && ls.len() == b0.depth_s() implies result_ok(
        eval_src(e, se, sls),
        run(fresh(b0, b2), env, ls),
        res,
        env,
        to_xty(rt),
        se.enums,
    ) by {
        let fr = funcs_rel(cx, env, se);
        assert(fr);
        assert(stys(se.funcs[g as int].sig.params@) == ps && s_callable(se, g)) by {
            reveal(funcs_rel);
        }
        lemma_run_fresh(b0, b1, b2, env, ls);
        match eval_args(ps, e->Call_1@, se, sls) {
            Err(x) => {},
            Ok(vs) => {
                let l1 = run(fresh(b0, b1), env, ls)->Ok_0;
                assert(slot_vals(out, env, l1).len() == out.len());
                lemma_call_core(e, cx, env, se, g, out.len() as usize, Expr::Const(Value::Int(0)), l1, vs);
                if let Ok(v) = call_src(e, se, vs) {
                    lemma_enc_len(v, rt, se.enums);
                }
                lemma_call_binds(e, cx, env, se, g, out, d, w, k, l1, vs);
                match call_src(e, se, vs) {
                    Err(x) => {},
                    Ok(v) => {
                        let lk = run(fresh(b1, b2), env, l1)->Ok_0;
                        let rs = enc(v, rt, se.enums);
                        assert(clean(res, env, lk));
                        assert(slot_vals(res, env, lk) =~= rs);
                        lemma_models_enc(v, rt, se.enums);
                    },
                }
            },
        }
    }
}

/// 型に属する値の列の長さは、型の列の長さである。
pub proof fn lemma_members_len(vs: Seq<SVal>, ts: Seq<STy>, enums: Seq<i64>)
    requires
        members(vs, ts, enums),
    ensures
        vs.len() == ts.len(),
{
}

} // verus!
