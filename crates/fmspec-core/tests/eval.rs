//! Evaluator の演算ごとの意味論、型エラー、境界値（仕様書 §14 の表）。

use fmspec_core::kernel::eval::EvalState;
use fmspec_core::kernel::eval::{eval, eval_prop, Ctx, ErrKind};
use fmspec_core::kernel::model::{BinOp, Expr, Func, Type, Value};

/// 評価の状態。テストの式は予算を使い切らない。
fn st() -> EvalState {
    EvalState::new(256, 1_000_000)
}

fn int(x: i64) -> Expr {
    Expr::Const(Value::Int(x))
}

fn boolean(b: bool) -> Expr {
    Expr::Const(Value::Bool(b))
}

fn bin(op: BinOp, a: Expr, b: Expr) -> Expr {
    Expr::Bin(op, Box::new(a), Box::new(b))
}

/// 状態 `[7, 1, 2]`（Int、Bool、Enum(0)）、引数 `[3]`、遷移後の状態 `[8, 0, 0]`、出力 `Int(9)` の環境で評価する。
fn run(e: &Expr) -> Result<Value, ErrKind> {
    let st_tys = vec![Type::Int(0, 10), Type::Bool, Type::Enum(0)];
    let arg_tys = vec![Type::Int(0, 5)];
    let (pre, args, post) = (vec![7, 1, 2], vec![3], vec![8, 0, 0]);
    let ctx = Ctx {
        st_tys: &st_tys,
        arg_tys: &arg_tys,
        pre: &pre,
        args: &args,
        post: &post,
        out: Some(Value::Int(9)),
        funcs: &Vec::new(),
        cur: 0,
        bound: 0,
    };
    eval(e, &ctx, &mut st())
}

/// 評価するとオーバーフローで失敗する式。
fn overflow() -> Expr {
    bin(BinOp::Add, int(i64::MAX), int(1))
}

#[test]
fn references_decode_by_type() {
    assert_eq!(run(&Expr::Var(0)), Ok(Value::Int(7)));
    assert_eq!(run(&Expr::Var(1)), Ok(Value::Bool(true)));
    assert_eq!(run(&Expr::Var(2)), Ok(Value::Enum(0, 2)));
    assert_eq!(run(&Expr::Arg(0)), Ok(Value::Int(3)));
    assert_eq!(run(&Expr::Next(0)), Ok(Value::Int(8)));
    assert_eq!(run(&Expr::Next(1)), Ok(Value::Bool(false)));
    assert_eq!(run(&Expr::Out), Ok(Value::Int(9)));
}

#[test]
fn unbound_references_fail() {
    assert_eq!(run(&Expr::Var(3)), Err(ErrKind::Unbound));
    assert_eq!(run(&Expr::Arg(1)), Err(ErrKind::Unbound));
    assert_eq!(run(&Expr::Next(usize::MAX)), Err(ErrKind::Unbound));
    let (tys, vals): (Vec<Type>, Vec<i64>) = (vec![], vec![]);
    let ctx = Ctx {
        st_tys: &tys,
        arg_tys: &tys,
        pre: &vals,
        args: &vals,
        post: &vals,
        out: None,
        funcs: &Vec::new(),
        cur: 0,
        bound: 0,
    };
    assert_eq!(eval(&Expr::Out, &ctx, &mut st()), Err(ErrKind::Unbound));
}

#[test]
fn arithmetic_detects_overflow_at_the_i64_boundary() {
    let (max, min) = (i64::MAX, i64::MIN);
    assert_eq!(run(&bin(BinOp::Add, int(max - 1), int(1))), Ok(Value::Int(max)));
    assert_eq!(run(&bin(BinOp::Add, int(max), int(1))), Err(ErrKind::Overflow));
    assert_eq!(run(&bin(BinOp::Add, int(min), int(-1))), Err(ErrKind::Overflow));
    assert_eq!(run(&bin(BinOp::Sub, int(min + 1), int(1))), Ok(Value::Int(min)));
    assert_eq!(run(&bin(BinOp::Sub, int(min), int(1))), Err(ErrKind::Overflow));
    assert_eq!(run(&bin(BinOp::Sub, int(0), int(min))), Err(ErrKind::Overflow));
    assert_eq!(run(&bin(BinOp::Mul, int(min), int(1))), Ok(Value::Int(min)));
    assert_eq!(run(&bin(BinOp::Mul, int(min), int(-1))), Err(ErrKind::Overflow));
    assert_eq!(
        run(&bin(BinOp::Mul, int(1 << 32), int(1 << 31))),
        Err(ErrKind::Overflow)
    );
    assert_eq!(
        run(&bin(BinOp::Mul, int(1 << 31), int(1 << 31))),
        Ok(Value::Int(1 << 62))
    );
    assert_eq!(run(&bin(BinOp::Mul, int(-3), int(4))), Ok(Value::Int(-12)));
}

#[test]
fn comparisons() {
    for (op, lt, eq, gt) in [
        (BinOp::Lt, true, false, false),
        (BinOp::Le, true, true, false),
        (BinOp::Gt, false, false, true),
        (BinOp::Ge, false, true, true),
        (BinOp::Eq, false, true, false),
        (BinOp::Ne, true, false, true),
    ] {
        assert_eq!(run(&bin(op, int(-1), int(2))), Ok(Value::Bool(lt)), "{op:?}");
        assert_eq!(run(&bin(op, int(2), int(2))), Ok(Value::Bool(eq)), "{op:?}");
        assert_eq!(run(&bin(op, int(3), int(2))), Ok(Value::Bool(gt)), "{op:?}");
    }
}

#[test]
fn equality_requires_the_same_kind() {
    let e = |k| Expr::Const(Value::Enum(0, k));
    assert_eq!(
        run(&bin(BinOp::Eq, boolean(true), boolean(true))),
        Ok(Value::Bool(true))
    );
    assert_eq!(
        run(&bin(BinOp::Ne, boolean(true), boolean(false))),
        Ok(Value::Bool(true))
    );
    assert_eq!(run(&bin(BinOp::Eq, e(2), Expr::Var(2))), Ok(Value::Bool(true)));
    assert_eq!(run(&bin(BinOp::Eq, e(1), Expr::Var(2))), Ok(Value::Bool(false)));
    assert_eq!(run(&bin(BinOp::Eq, int(1), boolean(true))), Err(ErrKind::TypeMismatch));
    assert_eq!(
        run(&bin(BinOp::Ne, e(1), Expr::Const(Value::Enum(1, 1)))),
        Err(ErrKind::TypeMismatch)
    );
    assert_eq!(run(&bin(BinOp::Eq, e(1), int(1))), Err(ErrKind::TypeMismatch));
}

#[test]
fn operators_reject_operands_of_the_wrong_type() {
    assert_eq!(run(&bin(BinOp::Add, boolean(true), int(1))), Err(ErrKind::TypeMismatch));
    assert_eq!(run(&bin(BinOp::Lt, int(1), boolean(true))), Err(ErrKind::TypeMismatch));
    assert_eq!(run(&Expr::Not(Box::new(int(1)))), Err(ErrKind::TypeMismatch));
    assert_eq!(
        run(&Expr::And(Box::new(int(1)), Box::new(boolean(true)))),
        Err(ErrKind::TypeMismatch)
    );
    assert_eq!(
        run(&Expr::And(Box::new(boolean(true)), Box::new(int(1)))),
        Err(ErrKind::TypeMismatch)
    );
    assert_eq!(
        run(&Expr::Ite(Box::new(int(1)), Box::new(int(1)), Box::new(int(2)))),
        Err(ErrKind::TypeMismatch)
    );
    let (tys, vals): (Vec<Type>, Vec<i64>) = (vec![], vec![]);
    let ctx = Ctx {
        st_tys: &tys,
        arg_tys: &tys,
        pre: &vals,
        args: &vals,
        post: &vals,
        out: None,
        funcs: &Vec::new(),
        cur: 0,
        bound: 0,
    };
    assert_eq!(eval_prop(&int(1), &ctx, &mut st()), Err(ErrKind::TypeMismatch));
}

#[test]
fn binary_operators_evaluate_the_left_operand_first() {
    // 左がオーバーフロー、右が未束縛。左の失敗が伝播する。
    assert_eq!(run(&bin(BinOp::Add, overflow(), Expr::Var(9))), Err(ErrKind::Overflow));
    assert_eq!(run(&bin(BinOp::Add, Expr::Var(9), overflow())), Err(ErrKind::Unbound));
    // 型エラーより先に、両辺の評価の失敗が伝播する。
    assert_eq!(run(&bin(BinOp::Add, boolean(true), overflow())), Err(ErrKind::Overflow));
}

#[test]
fn logical_operators_short_circuit() {
    let and = |a, b| Expr::And(Box::new(a), Box::new(b));
    let or = |a, b| Expr::Or(Box::new(a), Box::new(b));
    let implies = |a, b| Expr::Implies(Box::new(a), Box::new(b));
    let bad = || bin(BinOp::Gt, overflow(), int(0));
    assert_eq!(run(&and(boolean(false), bad())), Ok(Value::Bool(false)));
    assert_eq!(run(&and(boolean(true), bad())), Err(ErrKind::Overflow));
    assert_eq!(run(&and(bad(), boolean(false))), Err(ErrKind::Overflow));
    assert_eq!(run(&or(boolean(true), bad())), Ok(Value::Bool(true)));
    assert_eq!(run(&or(boolean(false), bad())), Err(ErrKind::Overflow));
    assert_eq!(run(&implies(boolean(false), bad())), Ok(Value::Bool(true)));
    assert_eq!(run(&implies(boolean(true), bad())), Err(ErrKind::Overflow));
    assert_eq!(run(&implies(boolean(true), boolean(false))), Ok(Value::Bool(false)));
    assert_eq!(run(&Expr::Not(Box::new(boolean(false)))), Ok(Value::Bool(true)));
}

#[test]
fn ite_evaluates_only_the_chosen_branch() {
    let ite = |c, a, b| Expr::Ite(Box::new(c), Box::new(a), Box::new(b));
    assert_eq!(run(&ite(boolean(true), int(1), overflow())), Ok(Value::Int(1)));
    assert_eq!(run(&ite(boolean(false), overflow(), int(2))), Ok(Value::Int(2)));
    assert_eq!(run(&ite(boolean(true), overflow(), int(2))), Err(ErrKind::Overflow));
}

#[test]
fn division_rounds_toward_negative_infinity() {
    let div = |a, b| run(&bin(BinOp::Div, int(a), int(b)));
    let rem = |a, b| run(&bin(BinOp::Mod, int(a), int(b)));
    // 商は負の無限大の方向に丸め、余りの符号は除数と同じになる（Ruby の `/` と `%`）。
    for (a, b, q, r) in [
        (7, 2, 3, 1),
        (-7, 2, -4, 1),
        (7, -2, -4, -1),
        (-7, -2, 3, -1),
        (-6, 3, -2, 0),
        (0, -3, 0, 0),
    ] {
        assert_eq!(div(a, b), Ok(Value::Int(q)), "{a} / {b}");
        assert_eq!(rem(a, b), Ok(Value::Int(r)), "{a} % {b}");
    }
    assert_eq!(div(1, 0), Err(ErrKind::DivByZero));
    assert_eq!(rem(0, 0), Err(ErrKind::DivByZero));
    // i64 の境界。実装は絶対値の符号なし除算で計算するので、両端の値で確かめる。
    let (max, min) = (i64::MAX, i64::MIN);
    assert_eq!(div(min, -1), Err(ErrKind::Overflow));
    assert_eq!(rem(min, -1), Ok(Value::Int(0)));
    assert_eq!(div(min, 1), Ok(Value::Int(min)));
    assert_eq!(div(min, min), Ok(Value::Int(1)));
    assert_eq!(rem(min, min), Ok(Value::Int(0)));
    assert_eq!(div(min, max), Ok(Value::Int(-2)));
    assert_eq!(rem(min, max), Ok(Value::Int(max - 1)));
    assert_eq!(div(max, min), Ok(Value::Int(-1)));
    assert_eq!(rem(max, min), Ok(Value::Int(-1)));
    assert_eq!(div(max, -1), Ok(Value::Int(-max)));
    assert_eq!(rem(min + 1, 2), Ok(Value::Int(1)));
}

#[test]
fn let_binds_locals_by_depth_from_the_outermost() {
    let let_ = |a, b| Expr::Let(Box::new(a), Box::new(b));
    // `Local(0)` は最も外側の束縛、`Local(1)` はその内側の束縛。
    assert_eq!(run(&let_(int(1), let_(int(2), Expr::Local(0)))), Ok(Value::Int(1)));
    assert_eq!(run(&let_(int(1), let_(int(2), Expr::Local(1)))), Ok(Value::Int(2)));
    assert_eq!(run(&let_(int(1), Expr::Local(1))), Err(ErrKind::Unbound));
    assert_eq!(run(&Expr::Local(0)), Err(ErrKind::Unbound));
    // 束縛は本体の外で見えない。
    assert_eq!(
        run(&bin(BinOp::Add, let_(int(1), Expr::Local(0)), Expr::Local(0))),
        Err(ErrKind::Unbound)
    );
    // 束縛する値は、本体が使わなくても評価する。
    assert_eq!(run(&let_(overflow(), boolean(true))), Err(ErrKind::Overflow));
}

#[test]
fn quantifiers_visit_codes_in_ascending_order() {
    let forall = |ty, lo, hi, body| Expr::Forall(ty, lo, hi, Box::new(body));
    let exists = |ty, lo, hi, body| Expr::Exists(ty, lo, hi, Box::new(body));
    let x = || Expr::Local(0);
    let int_ty = Type::Int(i64::MIN, i64::MAX);
    // 区間は両端を含む。
    let ge = |lo| bin(BinOp::Ge, x(), int(lo));
    assert_eq!(run(&forall(int_ty, 1, 3, ge(1))), Ok(Value::Bool(true)));
    assert_eq!(run(&forall(int_ty, 1, 3, ge(2))), Ok(Value::Bool(false)));
    assert_eq!(
        run(&exists(int_ty, 1, 3, bin(BinOp::Eq, x(), int(3)))),
        Ok(Value::Bool(true))
    );
    assert_eq!(
        run(&exists(int_ty, 1, 3, bin(BinOp::Eq, x(), int(4)))),
        Ok(Value::Bool(false))
    );
    // 空の区間。
    assert_eq!(run(&forall(int_ty, 1, 0, boolean(false))), Ok(Value::Bool(true)));
    assert_eq!(run(&exists(int_ty, 1, 0, boolean(true))), Ok(Value::Bool(false)));
    // 昇順にたどり、結果が決まった時点で止まる。後ろの値で起きるエラーは評価しない。
    // 結果が決まる前のエラーは保留して残りをたどり、後ろで結果が決まればその値、決まらなければ保留したエラーになる。
    let fails_at = |k| {
        Expr::Ite(
            Box::new(bin(BinOp::Eq, x(), int(k))),
            Box::new(overflow()),
            Box::new(bin(BinOp::Lt, x(), int(1))),
        )
    };
    assert_eq!(run(&forall(int_ty, 0, 2, fails_at(2))), Ok(Value::Bool(false)));
    assert_eq!(run(&forall(int_ty, 0, 2, fails_at(1))), Ok(Value::Bool(false)));
    assert_eq!(run(&forall(int_ty, 0, 1, fails_at(1))), Err(ErrKind::Overflow));
    assert_eq!(run(&exists(int_ty, -1, 2, fails_at(1))), Ok(Value::Bool(true)));
    // 束縛する値は量化の型で復号する。
    assert_eq!(run(&exists(Type::Bool, 0, 1, x())), Ok(Value::Bool(true)));
    assert_eq!(run(&forall(Type::Bool, 0, 1, x())), Ok(Value::Bool(false)));
    let is_label = |k| bin(BinOp::Eq, x(), Expr::Const(Value::Enum(0, k)));
    assert_eq!(run(&exists(Type::Enum(0), 0, 2, is_label(2))), Ok(Value::Bool(true)));
    // 本体が Bool でなければ型エラー。
    assert_eq!(run(&forall(int_ty, 0, 0, x())), Err(ErrKind::TypeMismatch));
    // i64 の上端で止まる（位置を進めるときにオーバーフローしない）。
    let max = i64::MAX;
    assert_eq!(run(&forall(int_ty, max - 1, max, ge(max - 1))), Ok(Value::Bool(true)));
    assert_eq!(
        run(&exists(int_ty, max, max, bin(BinOp::Eq, x(), int(max)))),
        Ok(Value::Bool(true))
    );
    // 外側の局所変数の後ろに束縛する。
    let nested = Expr::Let(
        Box::new(int(5)),
        Box::new(forall(int_ty, 0, 2, bin(BinOp::Lt, Expr::Local(1), Expr::Local(0)))),
    );
    assert_eq!(run(&nested), Ok(Value::Bool(true)));
}

#[test]
fn code_and_fail() {
    let code = |e| run(&Expr::Code(Box::new(e)));
    assert_eq!(code(boolean(true)), Ok(Value::Int(1)));
    assert_eq!(code(boolean(false)), Ok(Value::Int(0)));
    assert_eq!(code(int(-4)), Ok(Value::Int(-4)));
    assert_eq!(code(Expr::Var(2)), Ok(Value::Int(2)));
    assert_eq!(code(overflow()), Err(ErrKind::Overflow));
    assert_eq!(run(&Expr::Fail(Type::Bool, 7)), Err(ErrKind::Failed(7)));
    // 左の失敗が先に伝播する。
    assert_eq!(
        run(&bin(BinOp::Add, Expr::Fail(Type::Int(0, 1), 3), overflow())),
        Err(ErrKind::Failed(3))
    );
}

/// `sum(n) = if n == 0 then 0 else n + sum(n - 1)`。減少量は `n`。
fn sum_func(measure: Expr) -> Func {
    let rec = Expr::Let(
        Box::new(bin(BinOp::Sub, Expr::Local(0), int(1))),
        Box::new(Expr::Call(
            0,
            1,
            Box::new(bin(BinOp::Add, Expr::Local(0), Expr::Local(2))),
        )),
    );
    Func {
        params: vec![Type::Int(0, 10)],
        rets: vec![Type::Int(0, 100)],
        measure,
        body: vec![Expr::Ite(
            Box::new(bin(BinOp::Eq, Expr::Local(0), int(0))),
            Box::new(int(0)),
            Box::new(rec),
        )],
    }
}

/// 関数表 `funcs` のもとで、局所変数 `[x]` に関数 `g` を適用した結果を返す。
fn call(funcs: &Vec<Func>, g: usize, x: i64) -> Result<Value, ErrKind> {
    let (tys, vals): (Vec<Type>, Vec<i64>) = (vec![], vec![]);
    let ctx = Ctx {
        st_tys: &tys,
        arg_tys: &tys,
        pre: &vals,
        args: &vals,
        post: &vals,
        out: None,
        funcs,
        cur: funcs.len(),
        bound: 0,
    };
    eval(
        &Expr::Let(Box::new(int(x)), Box::new(Expr::Call(g, 1, Box::new(Expr::Local(1))))),
        &ctx,
        &mut st(),
    )
}

#[test]
fn recursive_call_evaluates_body() {
    let funcs = vec![sum_func(Expr::Local(0))];
    assert_eq!(call(&funcs, 0, 0), Ok(Value::Int(0)));
    assert_eq!(call(&funcs, 0, 4), Ok(Value::Int(10)));
    assert_eq!(call(&funcs, 0, 10), Ok(Value::Int(55)));
}

#[test]
fn call_fails_when_measure_does_not_decrease() {
    // 減少量が定数だと、自分への呼び出しで減少しない。
    let funcs = vec![sum_func(int(5))];
    assert_eq!(call(&funcs, 0, 0), Ok(Value::Int(0)));
    assert_eq!(call(&funcs, 0, 2), Err(ErrKind::Failed(7)));
    // 減少量が負なら、最初の呼び出しで失敗する。
    let funcs = vec![sum_func(bin(BinOp::Sub, Expr::Local(0), int(1)))];
    assert_eq!(call(&funcs, 0, 0), Err(ErrKind::Failed(7)));
    // 減少量が Int でなければ型の誤り。
    let funcs = vec![sum_func(Expr::Const(Value::Bool(true)))];
    assert_eq!(call(&funcs, 0, 0), Err(ErrKind::TypeMismatch));
}

#[test]
fn call_to_undefined_function_or_missing_argument_is_unbound() {
    let funcs = vec![sum_func(Expr::Local(0))];
    assert_eq!(call(&funcs, 1, 0), Err(ErrKind::Unbound));
    let (tys, vals): (Vec<Type>, Vec<i64>) = (vec![], vec![]);
    let ctx = Ctx {
        st_tys: &tys,
        arg_tys: &tys,
        pre: &vals,
        args: &vals,
        post: &vals,
        out: None,
        funcs: &funcs,
        cur: 1,
        bound: 0,
    };
    // 局所変数が引数の個数に足りない。
    assert_eq!(
        eval(&Expr::Call(0, 1, Box::new(int(0))), &ctx, &mut st()),
        Err(ErrKind::Unbound)
    );
}

/// 予算 `(depth, calls)` で、局所変数 `[x]` に関数 `g` を適用する。打ち切ったかどうかも返す。
fn call_with(funcs: &Vec<Func>, g: usize, x: i64, depth: u64, calls: u64) -> (Result<Value, ErrKind>, bool) {
    let (tys, vals): (Vec<Type>, Vec<i64>) = (vec![], vec![]);
    let ctx = Ctx {
        st_tys: &tys,
        arg_tys: &tys,
        pre: &vals,
        args: &vals,
        post: &vals,
        out: None,
        funcs,
        cur: funcs.len(),
        bound: 0,
    };
    let mut state = EvalState::new(depth, calls);
    let r = eval(
        &Expr::Let(Box::new(int(x)), Box::new(Expr::Call(g, 1, Box::new(Expr::Local(1))))),
        &ctx,
        &mut state,
    );
    (r, state.aborted)
}

#[test]
fn a_call_beyond_the_budget_aborts_instead_of_failing() {
    let funcs = vec![sum_func(Expr::Local(0))];
    // sum(4) は、sum(4) から sum(0) までの5回の呼び出しで、深さも5である。
    assert_eq!(call_with(&funcs, 0, 4, 5, 5), (Ok(Value::Int(10)), false));
    assert!(call_with(&funcs, 0, 4, 4, 100).1);
    assert!(call_with(&funcs, 0, 4, 100, 4).1);
    // 打ち切りは、評価エラーより前の呼び出しにだけ起きる。予算が足りれば、評価エラーはそのまま返る。
    let funcs = vec![sum_func(int(5))];
    assert_eq!(call_with(&funcs, 0, 2, 2, 2), (Err(ErrKind::Failed(7)), false));
}
