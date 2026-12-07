//! 関数の呼び出しの lowering。意味の保存は `preserve_call` にある。
//!
//! 引数を、引数の型に属することを確かめながら順に lower し、そのスロットを局所変数に積んで中核の呼び出しにする。
//! lowering の束縛は1つにつき1つの局所変数を束縛するので、結果のスロットごとに、同じ引数で呼び出す束縛を1つずつ置く。
//! `j` 番目の束縛は、呼び出しの結果のうち `j` 番目のスロットを値とする。結果の幅が0なら、値を使わない束縛を1つ置く。

use crate::kernel::expr_copy::copy_expr;
use crate::kernel::model::{Expr, Value};
use crate::lower::lowering::element;
#[cfg(verus_keep_ghost)]
use crate::lower::lowering::low_ok;
#[cfg(verus_keep_ghost)]
use crate::preserve::preserve_call::{args_ok, call_binds, lemma_args_base, lemma_args_step, lemma_call_bind_type};
#[cfg(verus_keep_ghost)]
use crate::preserve::preserve_call::{call_bind, lemma_call_lowers, lets};
#[cfg(verus_keep_ghost)]
use crate::slot::block::lemma_extends_refl;
use crate::slot::block::{bind, depth, need};
use crate::slot::expr_build::extend;
#[cfg(verus_keep_ghost)]
use crate::slot::expr_build::{all_pure, lemma_all_pure_mono, pure_below};
#[cfg(verus_keep_ghost)]
use crate::slot::lower_ctx::extends;
use crate::slot::lower_ctx::{Block, Bound, Fail, LowerCtx};
#[cfg(verus_keep_ghost)]
use crate::slot::lower_types::{binds_typed, blt, etys, has_ty, lemma_bind_typed, lemma_etys_concat, lemma_has_ty_blk};
#[cfg(verus_keep_ghost)]
use crate::slot::lower_types::{lemma_lts_len, lemma_tok_ext, lemma_typed_blk, lemma_typed_concat, lemma_xetys_of};
#[cfg(verus_keep_ghost)]
use crate::slot::lower_types::{lenv, tok, typed, xetys};
#[cfg(verus_keep_ghost)]
use crate::slot::preserve::{fresh, lemma_extends_trans};
#[cfg(verus_keep_ghost)]
use crate::slot::slot_types::{lemma_slot_tys_len, slot_tys, slot_tys_seq};
#[cfg(verus_keep_ghost)]
use crate::slot::total::{bound_tys, lemma_lim_ok_seq_at, lemma_sc_wf_mono, lim_ok, ok_s, sctx, sig_wf, tpre};
use crate::value::encoding::XType;
#[cfg(verus_keep_ghost)]
use crate::value::encoding::{lemma_stys, lemma_xwidth_of, sty, stys, to_xty, wf_stype, width, STy};
#[cfg(verus_keep_ghost)]
use crate::value::infer::{ir_type_of, lemma_args_typed_iff};
#[cfg(verus_keep_ghost)]
use crate::value::limits::{lemma_lim_small, small};
use crate::value::source::TExpr;
use crate::value::stype_exec::{stype_width, to_xtype};
use vstd::prelude::*;

verus! {

/// 式の列 `xs` を順に局所変数に積んでから `body` を評価する式。
fn lets_exec(xs: &Vec<Expr>, body: Expr) -> (r: Expr)
    ensures
        r == lets(xs@, body),
{
    let mut r = body;
    let mut i = xs.len();
    proof {
        assert(xs@.take(i as int) =~= xs@);
    }
    while i > 0
        invariant
            i <= xs@.len(),
            lets(xs@.take(i as int), r) == lets(xs@, body),
        decreases i,
    {
        proof {
            assert(xs@.take(i as int).drop_last() =~= xs@.take(i - 1));
            assert(xs@.take(i as int).last() == xs@[i - 1]);
        }
        i -= 1;
        r = Expr::Let(Box::new(copy_expr(&xs[i])), Box::new(r));
    }
    proof {
        assert(xs@.take(0) =~= Seq::<Expr>::empty());
    }
    r
}

/// 和。`usize` に収まらなければ `Fail::Depth` で失敗する。
fn add_depth(a: usize, b: usize) -> (r: Result<usize, Fail>)
    ensures
        r matches Ok(v) ==> v == a + b,
        r is Err ==> r == Err::<usize, Fail>(Fail::Depth),
{
    match a.checked_add(b) {
        Some(v) => Ok(v),
        None => Err(Fail::Depth),
    }
}

/// 関数の呼び出しを lower する。
pub(crate) fn low_call(e: &TExpr, cx: &LowerCtx, sc: &mut Vec<Bound>, blk: &mut Block) -> (r: Result<(XType, Vec<Expr>), Fail>)
    requires
        old(blk).wf(),
        e is Call,
    ensures
        low_ok(*e, *cx, old(sc)@, final(sc)@, *old(blk), *final(blk), r),
    decreases e, 2nat,
{
    let ghost pre = tpre(*e, *cx, old(sc)@, old(blk).depth_s());
    let ghost c = sctx(*cx);
    let ghost sc0 = sc@;
    let ghost bt = bound_tys(sc0);
    let ghost b0 = *blk;
    let ghost tp = pre && tok(*cx, sc0, b0);
    let ghost tv = lenv(*cx);
    let ghost enums = cx.enums@;
    proof {
        lemma_extends_refl(*blk);
    }
    match e {
        TExpr::Call(g, args) => {
            proof {
                assert(decreases_to!(*e => *args));
            }
            if *g >= cx.calls || *g >= cx.funcs.len() {
                return Err(Fail::Type);
            }
            let sig = &cx.funcs[*g];
            let ghost ps = stys(sig.params@);
            let ghost rt = sty(sig.ret);
            proof {
                lemma_stys(sig.params@);
                lemma_args_typed_iff(args@, ps, c, bt);
                assert(c.funcs[*g as int] == (ps, rt));
                if pre {
                    assert(sig_wf(cx.funcs@[*g as int], enums));
                    assert forall|j: int| 0 <= j < args@.len() implies lim_ok(#[trigger] args@[j], c, bt) by {
                        lemma_lim_ok_seq_at(args@, c, bt, j);
                    }
                }
            }
            if args.len() != sig.params.len() {
                return Err(Fail::Type);
            }
            proof {
                if pre {
                    assert forall|j: int| 0 <= j < args@.len() implies ir_type_of(#[trigger] args@[j], c, bt) == Some(
                        to_xty(ps[j]),
                    ) && wf_stype(ps[j], enums) && small(ps[j]) by {
                        assert(ok_s(sty(sig.params@[j]), enums));
                        lemma_lim_small(ps[j], enums);
                    }
                }
            }
            let mut out: Vec<Expr> = Vec::new();
            proof {
                lemma_args_base(*cx, sc0, b0, out@);
                assert(args@.take(0) =~= Seq::<TExpr>::empty());
                assert(ps.take(0) =~= Seq::<STy>::empty());
                if tp {
                    assert(slot_tys_seq(ps.take(0), enums) =~= Seq::empty());
                    assert(etys(slot_tys_seq(ps.take(0), enums)) =~= Seq::empty());
                }
            }
            let mut i = 0;
            while i < args.len()
                invariant
                    decreases_to!(*e => *args),
                    e is Call && e->Call_0 == *g && e->Call_1 == *args,
                    sc@ == sc0,
                    sc0 == old(sc)@,
                    b0 == *old(blk),
                    extends(b0, *blk),
                    i <= args@.len(),
                    args@.len() == sig.params@.len(),
                    ps == stys(sig.params@),
                    ps.len() == args@.len(),
                    forall|j: int| 0 <= j < sig.params@.len() ==> #[trigger] ps[j] == sty(sig.params@[j]),
                    *sig == cx.funcs@[*g as int],
                    args_ok(args@.take(i as int), ps.take(i as int), *cx, sc0, b0, *blk, out@),
                    pre == tpre(*e, *cx, sc0, b0.depth_s()),
                    c == sctx(*cx),
                    bt == bound_tys(sc0),
                    enums == cx.enums@,
                    pre ==> forall|j: int|
                        0 <= j < args@.len() ==> ir_type_of(#[trigger] args@[j], c, bt) == Some(to_xty(ps[j])) && lim_ok(
                            args@[j],
                            c,
                            bt,
                        ) && wf_stype(ps[j], enums) && small(ps[j]),
                    pre ==> all_pure(out@, blk.depth_s()),
                    tp == (pre && tok(*cx, sc0, b0)),
                    tv == lenv(*cx),
                    tp ==> tok(*cx, sc0, *blk) && typed(out@, etys(slot_tys_seq(ps.take(i as int), enums)), tv, blt(*blk, *cx)),
                decreases args.len() - i,
            {
                proof {
                    vstd::std_specs::vec::axiom_vec_index_decreases(*args, i as int);
                }
                let ghost b1 = *blk;
                let ghost o1 = out@;
                proof {
                    if pre {
                        lemma_sc_wf_mono(sc0, b0.depth_s(), b1.depth_s(), enums);
                        assert(ir_type_of(args@[i as int], c, bt) == Some(to_xty(ps[i as int])));
                    }
                }
                let x = element(&args[i], cx, sc, blk, &sig.params[i])?;
                extend(&mut out, &x);
                proof {
                    if pre {
                        lemma_all_pure_mono(o1, b1.depth_s(), blk.depth_s());
                        assert(all_pure(out@, blk.depth_s())) by {
                            assert forall|j: int| 0 <= j < out@.len() implies pure_below(#[trigger] out@[j], blk.depth_s()) by {
                                if j < o1.len() {
                                    assert(out@[j] == o1[j]);
                                } else {
                                    assert(out@[j] == x@[j - o1.len()]);
                                }
                            }
                        }
                    }
                    let pi = ps.take(i as int);
                    let pj = ps.take(i + 1);
                    assert(pj.drop_last() =~= pi);
                    assert(pj.last() == ps[i as int]);
                    if tp {
                        let ys = etys(slot_tys_seq(pi, enums));
                        lemma_typed_blk(o1, ys, *cx, b1, *blk);
                        lemma_typed_concat(o1, ys, x@, etys(slot_tys(ps[i as int], enums)), tv, blt(*blk, *cx));
                        lemma_etys_concat(slot_tys_seq(pi, enums), slot_tys(ps[i as int], enums));
                        assert(slot_tys_seq(pj, enums) == slot_tys_seq(pi, enums) + slot_tys(ps[i as int], enums));
                        lemma_tok_ext(*cx, sc0, b1, *blk);
                    }
                    lemma_extends_trans(b0, b1, *blk);
                    assert(args@.take(i + 1).drop_last() =~= args@.take(i as int));
                    assert(args@.take(i + 1).last() == args@[i as int]);
                    lemma_args_step(args@.take(i + 1), pj, *cx, sc0, b0, b1, *blk, o1, x@, out@);
                }
                i += 1;
            }
            proof {
                assert(args@.take(args@.len() as int) =~= args@);
                assert(ps.take(ps.len() as int) =~= ps);
            }
            let n = out.len();
            let w = need(stype_width(&sig.ret, &cx.enums))?;
            let k = if w == 0 {
                1
            } else {
                w
            };
            let d = depth(blk);
            let s1 = add_depth(d, n)?;
            let s2 = add_depth(s1, k)?;
            let s3 = add_depth(s2, k)?;
            if s3 >= usize::MAX - 1 {
                return Err(Fail::Depth);
            }
            let ghost b1 = *blk;
            let ghost pse = etys(slot_tys_seq(ps, enums));
            let ghost rs = etys(slot_tys(rt, enums));
            proof {
                lemma_extends_refl(*blk);
                assert(fresh(b1, *blk) =~= call_binds(out@, *g, d as nat, w as nat, 0));
                lemma_slot_tys_len(rt, enums);
                if pre {
                    assert(sig_wf(cx.funcs@[*g as int], enums));
                }
            }
            let mut j: usize = 0;
            while j < k
                invariant
                    sc@ == sc0,
                    sc0 == old(sc)@,
                    b0 == *old(blk),
                    extends(b0, b1),
                    extends(b1, *blk),
                    extends(b0, *blk),
                    pre == tpre(*e, *cx, sc0, b0.depth_s()),
                    tp == (pre && tok(*cx, sc0, b0)),
                    c == sctx(*cx),
                    bt == bound_tys(sc0),
                    d == b1.depth_s(),
                    blk.depth_s() == d + j,
                    j <= k,
                    k >= 1,
                    w <= k,
                    n == out@.len(),
                    d + n + k + k < usize::MAX - 1,
                    *sig == cx.funcs@[*g as int],
                    rt == sty(sig.ret),
                    ps == stys(sig.params@),
                    w == width(rt, enums),
                    rs == etys(slot_tys(rt, enums)),
                    rs.len() == w,
                    pse == etys(slot_tys_seq(ps, enums)),
                    enums == cx.enums@,
                    tv == lenv(*cx),
                    *g < cx.calls,
                    *g < cx.funcs@.len(),
                    fresh(b1, *blk) == call_binds(out@, *g, d as nat, w as nat, j as nat),
                    pre ==> all_pure(out@, d as nat),
                    tp ==> tok(*cx, sc0, b1) && typed(out@, pse, tv, blt(b1, *cx)),
                    tp ==> binds_typed(blk.outer@, blk.binds@, tv) && blk.outer@.len() == blk.base,
                    tp ==> forall|jj: int|
                        0 <= jj < j && jj < w ==> #[trigger] has_ty(Expr::Local((d + jj) as usize), tv, blt(*blk, *cx), rs[jj]),
                decreases k - j,
            {
                let cont = if j < w {
                    Expr::Local(d + j + n + j)
                } else {
                    Expr::Const(Value::Int(0))
                };
                let call = Expr::Call(*g, n, Box::new(cont));
                let be = lets_exec(&out, call);
                let ghost bb = *blk;
                proof {
                    assert(be == call_bind(out@, *g, d as nat, j as nat, w as nat));
                }
                let _x = bind(blk, be)?;
                proof {
                    lemma_extends_trans(b1, bb, *blk);
                    lemma_extends_trans(b0, b1, *blk);
                    assert(fresh(b1, *blk) =~= fresh(b1, bb).push(be));
                    assert(fresh(b1, *blk) =~= call_binds(out@, *g, d as nat, w as nat, (j + 1) as nat));
                    if tp {
                        let lt = blt(bb, *cx);
                        lemma_lts_len(bb.outer@, bb.binds@, tv);
                        lemma_typed_blk(out@, pse, *cx, b1, bb);
                        lemma_all_pure_mono(out@, d as nat, bb.depth_s());
                        lemma_slot_tys_len(rt, enums);
                        lemma_call_bind_type(out@, *g, d as nat, j as nat, w as nat, *cx, lt);
                        let y = if j < w {
                            rs[j as int]
                        } else {
                            crate::kernel::typing::ETy::Int
                        };
                        lemma_bind_typed(bb, *blk, be, _x, *cx, y);
                        assert forall|jj: int| 0 <= jj < j + 1 && jj < w implies #[trigger] has_ty(
                            Expr::Local((d + jj) as usize),
                            tv,
                            blt(*blk, *cx),
                            rs[jj],
                        ) by {
                            if jj < j {
                                lemma_has_ty_blk(Expr::Local((d + jj) as usize), rs[jj], *cx, bb, *blk);
                            }
                        }
                    }
                }
                j += 1;
            }
            let ghost b2 = *blk;
            let mut res: Vec<Expr> = Vec::new();
            let mut q: usize = 0;
            while q < w
                invariant
                    q <= w,
                    d + w < usize::MAX,
                    res@.len() == q,
                    forall|jj: int| 0 <= jj < q ==> #[trigger] res@[jj] == Expr::Local((d + jj) as usize),
                decreases w - q,
            {
                res.push(Expr::Local(d + q));
                q += 1;
            }
            let t = to_xtype(&sig.ret);
            proof {
                let rs_ = Seq::new(w as nat, |jj: int| Expr::Local((d + jj) as usize));
                assert(res@ =~= rs_);
                lemma_call_lowers(*e, *cx, sc0, b0, b1, b2, out@, *g, w as nat, k as nat, res@);
                lemma_extends_trans(b0, b1, b2);
                lemma_xwidth_of(rt, enums);
                if pre {
                    assert(all_pure(res@, b2.depth_s())) by {
                        assert forall|jj: int| 0 <= jj < res@.len() implies pure_below(#[trigger] res@[jj], b2.depth_s()) by {
                            assert(res@[jj] == Expr::Local((d + jj) as usize));
                        }
                    }
                    assert(ok_s(rt, enums));
                    assert(ir_type_of(*e, c, bt) == Some(to_xty(rt)));
                }
                if tp {
                    lemma_xetys_of(rt, enums);
                    assert(typed(res@, xetys(to_xty(rt), enums), tv, blt(b2, *cx))) by {
                        assert forall|jj: int| 0 <= jj < res@.len() implies #[trigger] has_ty(res@[jj], tv, blt(b2, *cx), rs[jj]) by {
                            assert(res@[jj] == Expr::Local((d + jj) as usize));
                        }
                    }
                }
            }
            Ok((t, res))
        },
        _ => {
            proof {
                assert(false);
            }
            Err(Fail::Type)
        },
    }
}

} // verus!
