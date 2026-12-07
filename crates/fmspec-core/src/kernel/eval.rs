//! 式の形式意味論と実行Evaluator。
//!
//! `eval_spec` が意味論の定義で、`eval` はそれと一致することを証明した実装である
//! （仕様書 §14.1 Evaluation Correctness）。
//! 局所変数（`let` と量化の束縛）を持つ式は `eval_l` で評価する。`eval_spec` は局所変数のない文脈での評価である。

use crate::kernel::model::*;
use std::collections::HashMap;
use std::sync::Arc;
#[allow(unused_imports)]
use vstd::arithmetic::div_mod::*;
use vstd::atomic_ghost::*;
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::std_specs::hash::{axiom_random_state_builds_valid_hashers, axiom_u64_obeys_hash_table_key_model};

verus! {

/// 評価と状態更新の失敗。
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ErrKind {
    /// 符号付き64ビット整数の範囲を超えた。
    Overflow,
    TypeMismatch,
    /// 束縛されていない変数、引数、出力を参照した。
    Unbound,
    /// 型の範囲外の値で状態または出力を更新しようとした。
    OutOfRange(i64),
    /// 0で割った。
    DivByZero,
    /// `Expr::Fail` による失敗。番号の意味はIRが定める。
    Failed(i64),
}

/// 関数の呼び出しの失敗の番号。減少量が負か、自分への呼び出しの減少量が呼び出し元の減少量より小さくない。
pub const FAIL_NOT_DECREASING: i64 = 7;

/// 式を評価する環境。状態と引数は符号化列で持つ。
pub struct Env {
    pub st_tys: Seq<Type>,
    pub arg_tys: Seq<Type>,
    pub pre: Seq<i64>,
    pub args: Seq<i64>,
    pub post: Seq<i64>,
    pub out: Option<Value>,
    /// 関数の表。
    pub funcs: Seq<Func>,
    /// 評価している関数の番号。関数の外では関数の数。
    pub cur: nat,
    /// 関数の外では使わない。関数の中では、減少量を評価しているなら0、本体を評価しているなら、その呼び出しの減少量に1を足した値。
    pub bound: nat,
}

/// 関数 `g` の減少量（`bound` が0）か本体を評価する環境。状態、引数、出力を持たない。
pub open spec fn func_env(env: Env, g: nat, bound: nat) -> Env {
    Env {
        st_tys: Seq::empty(),
        arg_tys: Seq::empty(),
        pre: Seq::empty(),
        args: Seq::empty(),
        post: Seq::empty(),
        out: None,
        funcs: env.funcs,
        cur: g,
        bound,
    }
}

/// 呼び出せる関数。自分より前の関数か、本体の中での自分自身。
pub open spec fn callable(env: Env, g: usize) -> bool {
    g < env.funcs.len() && (g < env.cur || (g == env.cur && env.bound > 0))
}

/// 減少量の検査に失敗する。負か、自分への呼び出しで呼び出し元の減少量より小さくない。
pub open spec fn not_decreasing(env: Env, g: usize, m: i64) -> bool {
    m < 0 || (g == env.cur && m + 1 >= env.bound)
}

/// 本体を評価した後の局所変数から、最後の `n` 個の値（結果）を取り出す。
pub open spec fn results(fl: Seq<Value>, n: nat) -> Result<Seq<Value>, ErrKind> {
    if n <= fl.len() {
        Ok(fl.subrange(fl.len() - n, fl.len() as int))
    } else {
        Err(ErrKind::Unbound)
    }
}

pub open spec fn decode(ty: Type, x: i64) -> Value {
    match ty {
        Type::Bool => Value::Bool(x != 0),
        Type::Int(_, _) => Value::Int(x),
        Type::Enum(id) => Value::Enum(id, x),
    }
}

pub open spec fn lookup(tys: Seq<Type>, xs: Seq<i64>, i: usize) -> Result<Value, ErrKind> {
    if i < tys.len() && i < xs.len() {
        Ok(decode(tys[i as int], xs[i as int]))
    } else {
        Err(ErrKind::Unbound)
    }
}

pub open spec fn same_kind(x: Value, y: Value) -> bool {
    match (x, y) {
        (Value::Bool(_), Value::Bool(_)) => true,
        (Value::Int(_), Value::Int(_)) => true,
        (Value::Enum(a, _), Value::Enum(b, _)) => a == b,
        _ => false,
    }
}

pub open spec fn int_result(r: int) -> Result<Value, ErrKind> {
    if i64::MIN <= r <= i64::MAX {
        Ok(Value::Int(r as i64))
    } else {
        Err(ErrKind::Overflow)
    }
}

/// 切り下げ除算。商を負の無限大の方向に丸める。`b` は0でない。
/// `int` の `/` はユークリッド除算なので、除数が負のときは両辺の符号を反転して正の除数で割る。
pub open spec fn floor_div(a: int, b: int) -> int {
    if b > 0 {
        a / b
    } else {
        (-a) / (-b)
    }
}

/// 切り下げ除算の余り。`a == b * floor_div(a, b) + floor_mod(a, b)` で、符号は除数と同じになる。
pub open spec fn floor_mod(a: int, b: int) -> int {
    a - b * floor_div(a, b)
}

pub open spec fn binop_spec(op: BinOp, x: Value, y: Value) -> Result<Value, ErrKind> {
    match op {
        BinOp::Eq => if same_kind(x, y) {
            Ok(Value::Bool(x == y))
        } else {
            Err(ErrKind::TypeMismatch)
        },
        BinOp::Ne => if same_kind(x, y) {
            Ok(Value::Bool(x != y))
        } else {
            Err(ErrKind::TypeMismatch)
        },
        _ => match (x, y) {
            (Value::Int(a), Value::Int(b)) => match op {
                BinOp::Add => int_result(a + b),
                BinOp::Sub => int_result(a - b),
                BinOp::Mul => int_result(a * b),
                BinOp::Div => if b == 0 {
                    Err(ErrKind::DivByZero)
                } else {
                    int_result(floor_div(a as int, b as int))
                },
                BinOp::Mod => if b == 0 {
                    Err(ErrKind::DivByZero)
                } else {
                    int_result(floor_mod(a as int, b as int))
                },
                BinOp::Lt => Ok(Value::Bool(a < b)),
                BinOp::Le => Ok(Value::Bool(a <= b)),
                BinOp::Gt => Ok(Value::Bool(a > b)),
                _ => Ok(Value::Bool(a >= b)),
            },
            _ => Err(ErrKind::TypeMismatch),
        },
    }
}

/// Bool として使う値。Bool 以外は型エラー。
pub open spec fn as_bool(r: Result<Value, ErrKind>) -> Result<bool, ErrKind> {
    match r {
        Ok(Value::Bool(b)) => Ok(b),
        Ok(_) => Err(ErrKind::TypeMismatch),
        Err(k) => Err(k),
    }
}

/// 値の符号。Bool は0と1、整数はその値、列挙型はラベルの添字。
pub open spec fn code_of(v: Value) -> i64 {
    match v {
        Value::Bool(b) => if b {
            1
        } else {
            0
        },
        Value::Int(x) => x,
        Value::Enum(_, k) => k,
    }
}

/// 式の意味論。評価した部分式のエラーだけが伝播する（仕様書 §4.2）。`ls` は局所変数の値。
///
/// 関数の呼び出しは、引数を評価し、引数の値で減少量を評価して検査し、本体を評価する。
/// 停止性の根拠は（評価している関数, 減少量に1を足した値, 式）の辞書式の順序である。
/// 呼び出せるのは自分より前の関数と、本体の中での自分自身で、自分への呼び出しは減少量が小さくなければ失敗する。
pub open spec fn eval_l(e: Expr, env: Env, ls: Seq<Value>) -> Result<Value, ErrKind>
    decreases env.cur, env.bound, e, 2int,
{
    match e {
        Expr::Const(v) => Ok(v),
        Expr::Var(i) => lookup(env.st_tys, env.pre, i),
        Expr::Arg(i) => lookup(env.arg_tys, env.args, i),
        Expr::Next(i) => lookup(env.st_tys, env.post, i),
        Expr::Out => match env.out {
            Some(v) => Ok(v),
            None => Err(ErrKind::Unbound),
        },
        Expr::Bin(op, a, b) => match eval_l(*a, env, ls) {
            Err(k) => Err(k),
            Ok(x) => match eval_l(*b, env, ls) {
                Err(k) => Err(k),
                Ok(y) => binop_spec(op, x, y),
            },
        },
        Expr::Not(a) => match as_bool(eval_l(*a, env, ls)) {
            Err(k) => Err(k),
            Ok(b) => Ok(Value::Bool(!b)),
        },
        Expr::And(a, b) => match as_bool(eval_l(*a, env, ls)) {
            Err(k) => Err(k),
            Ok(false) => Ok(Value::Bool(false)),
            Ok(true) => match as_bool(eval_l(*b, env, ls)) {
                Err(k) => Err(k),
                Ok(y) => Ok(Value::Bool(y)),
            },
        },
        Expr::Or(a, b) => match as_bool(eval_l(*a, env, ls)) {
            Err(k) => Err(k),
            Ok(true) => Ok(Value::Bool(true)),
            Ok(false) => match as_bool(eval_l(*b, env, ls)) {
                Err(k) => Err(k),
                Ok(y) => Ok(Value::Bool(y)),
            },
        },
        Expr::Implies(a, b) => match as_bool(eval_l(*a, env, ls)) {
            Err(k) => Err(k),
            Ok(false) => Ok(Value::Bool(true)),
            Ok(true) => match as_bool(eval_l(*b, env, ls)) {
                Err(k) => Err(k),
                Ok(y) => Ok(Value::Bool(y)),
            },
        },
        Expr::Ite(c, a, b) => match as_bool(eval_l(*c, env, ls)) {
            Err(k) => Err(k),
            Ok(true) => eval_l(*a, env, ls),
            Ok(false) => eval_l(*b, env, ls),
        },
        Expr::Local(i) => if i < ls.len() {
            Ok(ls[i as int])
        } else {
            Err(ErrKind::Unbound)
        },
        Expr::Let(a, b) => match eval_l(*a, env, ls) {
            Err(k) => Err(k),
            Ok(v) => eval_l(*b, env, ls.push(v)),
        },
        Expr::Forall(ty, lo, hi, body) => quant_l(true, ty, *body, env, ls, lo as int, hi as int, None),
        Expr::Exists(ty, lo, hi, body) => quant_l(false, ty, *body, env, ls, lo as int, hi as int, None),
        Expr::Code(a) => match eval_l(*a, env, ls) {
            Err(k) => Err(k),
            Ok(v) => Ok(Value::Int(code_of(v))),
        },
        Expr::Fail(_, k) => Err(ErrKind::Failed(k)),
        Expr::Call(_, _, k) => match call_l(e, env, ls) {
            Err(x) => Err(x),
            Ok(rs) => eval_l(*k, env, ls + rs),
        },
    }
}

/// 呼び出しの式 `e` の結果の値の列。引数は局所変数 `ls` の末尾の値である。
pub open spec fn call_l(e: Expr, env: Env, ls: Seq<Value>) -> Result<Seq<Value>, ErrKind>
    decreases env.cur, env.bound, e, 1int,
{
    match e {
        Expr::Call(g, n, _) => if n <= ls.len() && callable(env, g) {
            let vs = ls.subrange(ls.len() - n, ls.len() as int);
            let f = env.funcs[g as int];
            match eval_l(f.measure, func_env(env, g as nat, 0), vs) {
                Err(x) => Err(x),
                Ok(Value::Int(m)) => if not_decreasing(env, g, m) {
                    Err(ErrKind::Failed(FAIL_NOT_DECREASING))
                } else {
                    match eval_steps(f.body@, func_env(env, g as nat, (m + 1) as nat), vs) {
                        Err(x) => Err(x),
                        Ok(fl) => results(fl, f.rets@.len()),
                    }
                },
                Ok(_) => Err(ErrKind::TypeMismatch),
            }
        } else {
            Err(ErrKind::Unbound)
        },
        _ => Err(ErrKind::Unbound),
    }
}

/// 式の列を先頭から順に評価し、値を局所変数に積む。積み終えた局所変数を返す。
pub open spec fn eval_steps(es: Seq<Expr>, env: Env, ls: Seq<Value>) -> Result<Seq<Value>, ErrKind>
    decreases env.cur, env.bound, es, 1int,
{
    if es.len() == 0 {
        Ok(ls)
    } else {
        match eval_steps(es.drop_last(), env, ls) {
            Err(x) => Err(x),
            Ok(l) => match eval_l(es.last(), env, l) {
                Err(x) => Err(x),
                Ok(v) => Ok(l.push(v)),
            },
        }
    }
}

/// 量化の意味論。符号 `x..=hi` を昇順にたどる。`all` が真なら forall、偽なら exists である。
/// 本体の値が `all` と異なった時点で、その値を返す。
/// 本体の評価が失敗したら、最初の失敗を `pend` に保留して、残りをたどる。
/// たどり終えたら、保留した失敗があればそれを、なければ `all` を返す。
/// したがって、失敗するかどうかと成功したときの値は、たどる順に依らない。
pub open spec fn quant_l(
    all: bool,
    ty: Type,
    body: Expr,
    env: Env,
    ls: Seq<Value>,
    x: int,
    hi: int,
    pend: Option<ErrKind>,
) -> Result<Value, ErrKind>
    decreases env.cur, env.bound, body, hi - x + 3,
{
    if x > hi {
        match pend {
            Some(k) => Err(k),
            None => Ok(Value::Bool(all)),
        }
    } else {
        match as_bool(eval_l(body, env, ls.push(decode(ty, x as i64)))) {
            Err(k) => quant_l(all, ty, body, env, ls, x + 1, hi, if pend is Some { pend } else { Some(k) }),
            Ok(b) => if b == all {
                quant_l(all, ty, body, env, ls, x + 1, hi, pend)
            } else {
                Ok(Value::Bool(b))
            },
        }
    }
}

/// 局所変数のない文脈での式の意味論。
pub open spec fn eval_spec(e: Expr, env: Env) -> Result<Value, ErrKind> {
    eval_l(e, env, Seq::empty())
}



/// 述語（不変条件、guard、契約、終端条件）としての評価。
pub open spec fn prop_spec(e: Expr, env: Env) -> Result<bool, ErrKind> {
    as_bool(eval_spec(e, env))
}

// ---- 実行Evaluator ----

/// 評価の状態。関数の呼び出しの予算（入れ子の深さの残りと、呼び出しの回数の残り）と、覚えた値の表を持つ。
/// どちらかが尽きた呼び出しは評価せず、`aborted` を立てて評価を打ち切る。
/// 打ち切った評価の結果は意味を持たない。`aborted` が立っていなければ、結果は意味論と一致する。
/// 予算は意味論に現れない。意味論の値は予算によらず、予算は実行の評価器が結果を出せるかだけを決める。
///
/// 呼び出しの回数の残りは、1つの式（guard、更新、出力、不変条件、契約、終端条件、写像の式）の評価を
/// 始めるたびに `max_calls` に戻す。同じ式を同じ値で評価すれば、探索でも証拠の検査でも同じ回数を使う。
///
/// 覚えた値の表（`memo`）は、関数と引数の値から、減少量と本体の値への表である（[`MemoEntry`]）。
/// 表を引けた呼び出しは本体を評価せず、予算も使わない。表も、1つの式の評価を始めるたびに空にする。
/// 式をまたいで残すと、表を引けるかどうかが前に評価した式によって変わり、同じ式に使う予算が、探索と証拠の検査で
/// 食い違いうるからである。表の項目が意味論の値と等しいこと（[`memo_ok`]）は、評価器の中で保つ。
/// 表の大きさ（`memo_size`）は項目の重み（[`memo_weight`]）の和で、[`MEMO_LIMIT`] を超えそうになったら表を空にする。
///
/// 止めるフラグ（`stop`）があれば、表を引けなかった呼び出しの [`POLL_CALLS`] 回ごとにフラグを読み、立っていれば
/// 予算が尽きたときと同じく `aborted` を立てて評価を打ち切る。フラグは評価の外（期限や中断を見張るスレッド）が立てる。
/// フラグを立てる時刻は実行ごとに違うので、フラグで打ち切った評価の結果は、予算で打ち切った評価と同じく使わない。
pub struct EvalState {
    pub depth: u64,
    pub max_calls: u64,
    pub calls: u64,
    pub aborted: bool,
    pub memo: HashMap<u64, Vec<MemoEntry>>,
    pub memo_size: usize,
    pub stop: Option<Arc<StopFlag>>,
    pub poll: u64,
}

/// 止めるフラグを読む間隔（表を引けなかった呼び出しの回数）。
pub const POLL_CALLS: u64 = 1024;

impl EvalState {
    /// 入れ子の深さの上限 `depth` と、1つの式の評価での呼び出しの回数の上限 `calls` を持つ状態。
    pub fn new(depth: u64, calls: u64) -> (r: EvalState)
        ensures
            !r.aborted,
    {
        broadcast use axiom_u64_obeys_hash_table_key_model, axiom_random_state_builds_valid_hashers;

        EvalState { depth, max_calls: calls, calls, aborted: false, memo: HashMap::new(), memo_size: 0, stop: None, poll: 0 }
    }

    /// [`EvalState::new`] に、止めるフラグ `stop` を持たせた状態。
    pub fn with_stop(depth: u64, calls: u64, stop: Arc<StopFlag>) -> (r: EvalState)
        ensures
            !r.aborted,
    {
        broadcast use axiom_u64_obeys_hash_table_key_model, axiom_random_state_builds_valid_hashers;

        EvalState { depth, max_calls: calls, calls, aborted: false, memo: HashMap::new(), memo_size: 0, stop: Some(stop), poll: 0 }
    }

    /// 止めるフラグが立っているかを、[`POLL_CALLS`] 回に1回だけ読む。
    fn stop_requested(&mut self) -> (r: bool)
        ensures
            final(self).depth == old(self).depth,
            final(self).max_calls == old(self).max_calls,
            final(self).calls == old(self).calls,
            final(self).aborted == old(self).aborted,
            final(self).memo == old(self).memo,
    {
        if self.poll > 0 {
            self.poll = self.poll - 1;
            return false;
        }
        self.poll = POLL_CALLS;
        match &self.stop {
            Some(flag) => flag.is_set(),
            None => false,
        }
    }
}

struct_with_invariants!{
    /// 評価を止めるフラグ。どのスレッドからも立てられ、読める。一度立てたフラグは下ろさない。
    pub struct StopFlag {
        flag: AtomicBool<_, (), _>,
    }

    #[verifier::type_invariant]
    spec fn wf(&self) -> bool {
        invariant on flag with () is (v: bool, g: ()) {
            true
        }
    }
}

impl StopFlag {
    /// 立っていないフラグ。
    pub fn new() -> (r: Self) {
        StopFlag { flag: AtomicBool::new(Ghost(()), false, Tracked(())) }
    }

    /// フラグを立てる。
    pub fn set(&self) {
        proof {
            use_type_invariant(self);
        }
        atomic_with_ghost!(&self.flag => store(true); ghost g => {});
    }

    /// フラグが立っているか。
    pub fn is_set(&self) -> bool {
        proof {
            use_type_invariant(self);
        }
        atomic_with_ghost!(&self.flag => load(); ghost g => {})
    }
}

/// 覚えた値の表の項目。関数 `g` を引数の値 `args` で呼んだときの減少量 `m` と、本体の値（結果の列か評価エラー）。
pub struct MemoEntry {
    pub g: usize,
    pub args: Vec<Value>,
    pub m: i64,
    pub body: Result<Vec<Value>, ErrKind>,
}

/// 関数の表 `funcs` の `g` 番目の関数を評価する環境（[`func_env`] と同じ。関数の表だけで決まる）。
pub open spec fn fenv(funcs: Seq<Func>, g: nat, bound: nat) -> Env {
    Env {
        st_tys: Seq::empty(),
        arg_tys: Seq::empty(),
        pre: Seq::empty(),
        args: Seq::empty(),
        post: Seq::empty(),
        out: None,
        funcs,
        cur: g,
        bound,
    }
}

/// 関数 `g` を引数の値 `vs` で呼ぶと、減少量が0以上の `m` で、本体の値が `b` である（[`call_l`] の、呼び出し元によらない部分）。
pub open spec fn memo_holds(funcs: Seq<Func>, g: usize, vs: Seq<Value>, m: i64, b: Result<Seq<Value>, ErrKind>) -> bool {
    g < funcs.len() && m >= 0 && eval_l(funcs[g as int].measure, fenv(funcs, g as nat, 0), vs) == Ok::<Value, ErrKind>(
        Value::Int(m),
    ) && b == match eval_steps(funcs[g as int].body@, fenv(funcs, g as nat, (m + 1) as nat), vs) {
        Err(x) => Err(x),
        Ok(fl) => results(fl, funcs[g as int].rets@.len()),
    }
}

pub open spec fn body_view(b: Result<Vec<Value>, ErrKind>) -> Result<Seq<Value>, ErrKind> {
    match b {
        Ok(v) => Ok(v@),
        Err(x) => Err(x),
    }
}

/// 表のどの項目も、関数の表 `funcs` の意味論の値と等しい。
pub open spec fn memo_ok(funcs: Seq<Func>, memo: Map<u64, Vec<MemoEntry>>) -> bool {
    forall|h: u64, i: int|
        #[trigger] memo.contains_key(h) && 0 <= i < memo[h]@.len() ==> memo_holds(
            funcs,
            (#[trigger] memo[h]@[i]).g,
            memo[h]@[i].args@,
            memo[h]@[i].m,
            body_view(memo[h]@[i].body),
        )
}

/// 表の大きさ（項目の重みの和）の上限。超えそうになったら表を空にする。表を空にしても、評価の結果は変わらない。
/// 重みは値の数を単位にするので、値1つの大きさ（24バイト）を掛けると、表のメモリの見当になる（約50 MB）。
const MEMO_LIMIT: usize = 2_097_152; // 2^21

/// 項目1つの、値の列のほかの分（関数の番号、減少量、列の管理、表の管理）の重み。値の数に換算した見当。
const MEMO_ENTRY_WEIGHT: usize = 4;

/// 項目の重み。引数の値の数と、結果の値の数と、[`MEMO_ENTRY_WEIGHT`] の和。[`MEMO_LIMIT`] で頭打ちにする。
fn memo_weight(x: &MemoEntry) -> (w: usize)
    ensures
        w <= MEMO_LIMIT,
{
    let a = x.args.len();
    let r = match &x.body {
        Ok(vs) => vs.len(),
        Err(_) => 0,
    };
    if a >= MEMO_LIMIT || r >= MEMO_LIMIT {
        MEMO_LIMIT
    } else {
        let w = a + r + MEMO_ENTRY_WEIGHT;
        if w > MEMO_LIMIT {
            MEMO_LIMIT
        } else {
            w
        }
    }
}

/// 表のキー。関数の番号と引数の値のハッシュ。項目は引数の値そのものを持ち、引くときに比べるので、
/// キーが衝突しても結果は変わらない。
fn memo_key(g: usize, vs: &Vec<Value>) -> u64 {
    let mut h: u64 = (g as u64) ^ 0xcbf2_9ce4_8422_2325;
    let mut i = 0;
    while i < vs.len()
        decreases vs.len() - i,
    {
        let x: u64 = match vs[i] {
            Value::Bool(b) => if b {
                1
            } else {
                0
            },
            Value::Int(x) => x as u64,
            Value::Enum(id, x) => (x as u64) ^ (id as u64).wrapping_mul(0x9e37_79b9_7f4a_7c15),
        };
        h = (h ^ x).wrapping_mul(0x0100_0000_01b3);
        i += 1;
    }
    h
}

fn values_eq(a: &Vec<Value>, b: &Vec<Value>) -> (r: bool)
    ensures
        r == (a@ == b@),
{
    if a.len() != b.len() {
        return false;
    }
    let mut i = 0;
    while i < a.len()
        invariant
            i <= a@.len(),
            a@.len() == b@.len(),
            forall|q: int| 0 <= q < i ==> a@[q] == b@[q],
        decreases a.len() - i,
    {
        if !value_eq(&a[i], &b[i]) {
            return false;
        }
        i += 1;
    }
    assert(a@ =~= b@);
    true
}

fn copy_values(v: &Vec<Value>) -> (r: Vec<Value>)
    ensures
        r@ == v@,
{
    let mut r: Vec<Value> = Vec::new();
    let mut i = 0;
    while i < v.len()
        invariant
            i <= v@.len(),
            r@ == v@.subrange(0, i as int),
        decreases v.len() - i,
    {
        r.push(v[i]);
        i += 1;
        assert(r@ =~= v@.subrange(0, i as int));
    }
    assert(r@ =~= v@);
    r
}

/// 表から、関数 `g` を引数の値 `vs` で呼んだときの減少量と本体の値を引く。
fn memo_find(memo: &HashMap<u64, Vec<MemoEntry>>, h: u64, g: usize, vs: &Vec<Value>, Ghost(funcs): Ghost<Seq<Func>>) -> (r:
    Option<(i64, Result<Vec<Value>, ErrKind>)>)
    requires
        memo_ok(funcs, memo@),
    ensures
        r matches Some((m, b)) ==> memo_holds(funcs, g, vs@, m, body_view(b)),
{
    broadcast use axiom_u64_obeys_hash_table_key_model;

    match memo.get(&h) {
        Some(bucket) => {
            let mut i = 0;
            while i < bucket.len()
                invariant
                    memo@.contains_key(h),
                    *bucket == memo@[h],
                    memo_ok(funcs, memo@),
                decreases bucket.len() - i,
            {
                let x = &bucket[i];
                if x.g == g && values_eq(&x.args, vs) {
                    let b = match &x.body {
                        Ok(rs) => Ok(copy_values(rs)),
                        Err(k) => Err(*k),
                    };
                    return Some((x.m, b));
                }
                i += 1;
            }
            None
        },
        None => None,
    }
}

/// 表に項目を加える。表が上限に達していたら、先に空にする。
/// 表の大きさ `size` に項目の重みを足す。上限を超えるなら、先に表を空にする。
fn memo_add(
    memo: &mut HashMap<u64, Vec<MemoEntry>>,
    size: &mut usize,
    h: u64,
    x: MemoEntry,
    Ghost(funcs): Ghost<Seq<Func>>,
)
    requires
        memo_ok(funcs, old(memo)@),
        memo_holds(funcs, x.g, x.args@, x.m, body_view(x.body)),
    ensures
        memo_ok(funcs, final(memo)@),
{
    broadcast use axiom_u64_obeys_hash_table_key_model;

    let w = memo_weight(&x);
    if *size > MEMO_LIMIT || MEMO_LIMIT - *size < w {
        memo.clear();
        *size = 0;
    }
    *size = *size + w;
    let mut bucket: Vec<MemoEntry> = Vec::new();
    if let Some(b) = memo.remove(&h) {
        bucket = b;
    }
    bucket.push(x);
    memo.insert(h, bucket);
}

/// 表を空にする。空の表は、どの関数の表についても [`memo_ok`] を満たす。
fn memo_clear(memo: &mut HashMap<u64, Vec<MemoEntry>>)
    ensures
        final(memo)@ == Map::<u64, Vec<MemoEntry>>::empty(),
{
    broadcast use axiom_u64_obeys_hash_table_key_model;

    if memo.len() != 0 {
        memo.clear();
    }
    assert(memo@ =~= Map::<u64, Vec<MemoEntry>>::empty());
}

/// 打ち切りの後も、打ち切った状態のままである。
pub open spec fn stays(a: EvalState, b: EvalState) -> bool {
    a.aborted ==> b.aborted
}

/// 実行時の環境。`view` が意味論の `Env` を与える。
pub struct Ctx<'a> {
    pub st_tys: &'a Vec<Type>,
    pub arg_tys: &'a Vec<Type>,
    pub pre: &'a Vec<i64>,
    pub args: &'a Vec<i64>,
    pub post: &'a Vec<i64>,
    pub out: Option<Value>,
    pub funcs: &'a Vec<Func>,
    pub cur: usize,
    pub bound: u64,
}

impl<'a> Ctx<'a> {
    pub open spec fn view(&self) -> Env {
        Env {
            st_tys: self.st_tys@,
            arg_tys: self.arg_tys@,
            pre: self.pre@,
            args: self.args@,
            post: self.post@,
            out: self.out,
            funcs: self.funcs@,
            cur: self.cur as nat,
            bound: self.bound as nat,
        }
    }
}

pub fn decode_value(ty: &Type, x: i64) -> (v: Value)
    ensures
        v == decode(*ty, x),
{
    match ty {
        Type::Bool => Value::Bool(x != 0),
        Type::Int(_, _) => Value::Int(x),
        Type::Enum(id) => Value::Enum(*id, x),
    }
}

fn lookup_value(tys: &Vec<Type>, xs: &Vec<i64>, i: usize) -> (r: Result<Value, ErrKind>)
    ensures
        r == lookup(tys@, xs@, i),
{
    if i < tys.len() && i < xs.len() {
        Ok(decode_value(&tys[i], xs[i]))
    } else {
        Err(ErrKind::Unbound)
    }
}

pub fn value_eq(x: &Value, y: &Value) -> (r: bool)
    ensures
        r == (*x == *y),
{
    match (x, y) {
        (Value::Bool(a), Value::Bool(b)) => *a == *b,
        (Value::Int(a), Value::Int(b)) => *a == *b,
        (Value::Enum(i, a), Value::Enum(j, b)) => *i == *j && *a == *b,
        _ => false,
    }
}

fn same_kind_exec(x: &Value, y: &Value) -> (r: bool)
    ensures
        r == same_kind(*x, *y),
{
    match (x, y) {
        (Value::Bool(_), Value::Bool(_)) => true,
        (Value::Int(_), Value::Int(_)) => true,
        (Value::Enum(a, _), Value::Enum(b, _)) => *a == *b,
        _ => false,
    }
}

fn checked(r: Option<i64>) -> (v: Result<Value, ErrKind>)
    ensures
        v == match r {
            Some(z) => Ok::<Value, ErrKind>(Value::Int(z)),
            None => Err::<Value, ErrKind>(ErrKind::Overflow),
        },
{
    match r {
        Some(z) => Ok(Value::Int(z)),
        None => Err(ErrKind::Overflow),
    }
}

/// `x` を正の `d` で割った切り下げ除算の商と余り。
fn pos_divmod(x: i128, d: i128) -> (r: (i128, i128))
    requires
        -0x8000_0000_0000_0000 <= x <= 0x8000_0000_0000_0000,
        1 <= d <= 0x8000_0000_0000_0000,
    ensures
        r.0 == x as int / d as int,
        r.1 == x - d * r.0,
        0 <= r.1 < d,
        -0x8000_0000_0000_0001 <= r.0 <= 0x8000_0000_0000_0000,
{
    if x >= 0 {
        let ux = x as u128;
        let ud = d as u128;
        let q = ux / ud;
        let rr = ux % ud;
        proof {
            lemma_fundamental_div_mod(x as int, d as int);
            lemma_mod_pos_bound(x as int, d as int);
            assert(q as int <= x) by (nonlinear_arith)
                requires
                    x == d * q + rr,
                    rr >= 0,
                    d >= 1,
                    q >= 0,
            ;
        }
        (q as i128, rr as i128)
    } else {
        let ux = (-x) as u128;
        let ud = d as u128;
        let t = (ux - 1) / ud;
        let r0 = (ux - 1) % ud;
        proof {
            lemma_fundamental_div_mod((ux - 1) as int, d as int);
            lemma_mod_pos_bound((ux - 1) as int, d as int);
            assert(t as int <= ux - 1) by (nonlinear_arith)
                requires
                    ux - 1 == d * t + r0,
                    r0 >= 0,
                    d >= 1,
                    t >= 0,
            ;
            assert(x == d * (-t - 1) + (d - r0 - 1)) by (nonlinear_arith)
                requires
                    ux - 1 == d * t + r0,
                    x == -ux,
            ;
            lemma_fundamental_div_mod_converse(x as int, d as int, -t - 1, d - r0 - 1);
        }
        (-(t as i128) - 1, d - (r0 as i128) - 1)
    }
}

/// 切り下げ除算の商と余り。
fn floor_divmod(a: i64, b: i64) -> (r: (i128, i128))
    requires
        b != 0,
    ensures
        r.0 == floor_div(a as int, b as int),
        r.1 == floor_mod(a as int, b as int),
{
    if b > 0 {
        pos_divmod(a as i128, b as i128)
    } else {
        let (q, rr) = pos_divmod(-(a as i128), -(b as i128));
        proof {
            assert(floor_mod(a as int, b as int) == -rr) by (nonlinear_arith)
                requires
                    rr == -(a as int) - (-(b as int)) * q,
                    q == floor_div(a as int, b as int),
            ;
        }
        (q, -rr)
    }
}

fn int_result_exec(q: i128) -> (r: Result<Value, ErrKind>)
    ensures
        r == int_result(q as int),
{
    if i64::MIN as i128 <= q && q <= i64::MAX as i128 {
        Ok(Value::Int(q as i64))
    } else {
        Err(ErrKind::Overflow)
    }
}

fn binop(op: &BinOp, x: &Value, y: &Value) -> (r: Result<Value, ErrKind>)
    ensures
        r == binop_spec(*op, *x, *y),
{
    match op {
        BinOp::Eq => if same_kind_exec(x, y) {
            Ok(Value::Bool(value_eq(x, y)))
        } else {
            Err(ErrKind::TypeMismatch)
        },
        BinOp::Ne => if same_kind_exec(x, y) {
            Ok(Value::Bool(!value_eq(x, y)))
        } else {
            Err(ErrKind::TypeMismatch)
        },
        _ => match (x, y) {
            (Value::Int(a), Value::Int(b)) => match op {
                BinOp::Add => checked(a.checked_add(*b)),
                BinOp::Sub => checked(a.checked_sub(*b)),
                BinOp::Mul => checked(a.checked_mul(*b)),
                BinOp::Div => if *b == 0 {
                    Err(ErrKind::DivByZero)
                } else {
                    int_result_exec(floor_divmod(*a, *b).0)
                },
                BinOp::Mod => if *b == 0 {
                    Err(ErrKind::DivByZero)
                } else {
                    int_result_exec(floor_divmod(*a, *b).1)
                },
                BinOp::Lt => Ok(Value::Bool(*a < *b)),
                BinOp::Le => Ok(Value::Bool(*a <= *b)),
                BinOp::Gt => Ok(Value::Bool(*a > *b)),
                _ => Ok(Value::Bool(*a >= *b)),
            },
            _ => Err(ErrKind::TypeMismatch),
        },
    }
}

fn to_bool(r: Result<Value, ErrKind>) -> (b: Result<bool, ErrKind>)
    ensures
        b == as_bool(r),
{
    match r {
        Ok(Value::Bool(b)) => Ok(b),
        Ok(_) => Err(ErrKind::TypeMismatch),
        Err(k) => Err(k),
    }
}

fn code_exec(v: &Value) -> (r: i64)
    ensures
        r == code_of(*v),
{
    match v {
        Value::Bool(b) => if *b {
            1
        } else {
            0
        },
        Value::Int(x) => *x,
        Value::Enum(_, k) => *k,
    }
}

/// 式を評価する。結果は意味論 `eval_spec` と一致する。
pub fn eval(e: &Expr, c: &Ctx, st: &mut EvalState) -> (r: Result<Value, ErrKind>)
    ensures
        stays(*old(st), *final(st)),
        c.funcs@.len() == 0 ==> final(st).aborted == old(st).aborted,
        !final(st).aborted ==> r == eval_spec(*e, c@),
{
    let mut ls: Vec<Value> = Vec::new();
    assert(ls@ =~= Seq::<Value>::empty());
    st.calls = st.max_calls;
    memo_clear(&mut st.memo);
    st.memo_size = 0;
    eval_in(e, c, &mut ls, st)
}

/// 局所変数 `ls` の下で式を評価する。結果は意味論 `eval_l` と一致する。
#[verifier::loop_isolation(false)]
fn eval_in(e: &Expr, c: &Ctx, ls: &mut Vec<Value>, st: &mut EvalState) -> (r: Result<Value, ErrKind>)
    requires
        memo_ok(c.funcs@, old(st).memo@),
    ensures
        memo_ok(c.funcs@, final(st).memo@),
        stays(*old(st), *final(st)),
        c.funcs@.len() == 0 ==> final(st).aborted == old(st).aborted,
        !final(st).aborted ==> r == eval_l(*e, c@, old(ls)@),
        !final(st).aborted ==> final(st).depth == old(st).depth,
        final(ls)@ == old(ls)@,
    decreases c.cur, c.bound, e, 0int,
{
    match e {
        Expr::Const(v) => Ok(*v),
        Expr::Var(i) => lookup_value(c.st_tys, c.pre, *i),
        Expr::Arg(i) => lookup_value(c.arg_tys, c.args, *i),
        Expr::Next(i) => lookup_value(c.st_tys, c.post, *i),
        Expr::Out => match c.out {
            Some(v) => Ok(v),
            None => Err(ErrKind::Unbound),
        },
        Expr::Bin(op, a, b) => match eval_in(a, c, ls, st) {
            Err(k) => Err(k),
            Ok(x) => match eval_in(b, c, ls, st) {
                Err(k) => Err(k),
                Ok(y) => binop(op, &x, &y),
            },
        },
        Expr::Not(a) => match to_bool(eval_in(a, c, ls, st)) {
            Err(k) => Err(k),
            Ok(b) => Ok(Value::Bool(!b)),
        },
        Expr::And(a, b) => match to_bool(eval_in(a, c, ls, st)) {
            Err(k) => Err(k),
            Ok(false) => Ok(Value::Bool(false)),
            Ok(true) => match to_bool(eval_in(b, c, ls, st)) {
                Err(k) => Err(k),
                Ok(y) => Ok(Value::Bool(y)),
            },
        },
        Expr::Or(a, b) => match to_bool(eval_in(a, c, ls, st)) {
            Err(k) => Err(k),
            Ok(true) => Ok(Value::Bool(true)),
            Ok(false) => match to_bool(eval_in(b, c, ls, st)) {
                Err(k) => Err(k),
                Ok(y) => Ok(Value::Bool(y)),
            },
        },
        Expr::Implies(a, b) => match to_bool(eval_in(a, c, ls, st)) {
            Err(k) => Err(k),
            Ok(false) => Ok(Value::Bool(true)),
            Ok(true) => match to_bool(eval_in(b, c, ls, st)) {
                Err(k) => Err(k),
                Ok(y) => Ok(Value::Bool(y)),
            },
        },
        Expr::Ite(cond, a, b) => match to_bool(eval_in(cond, c, ls, st)) {
            Err(k) => Err(k),
            Ok(true) => eval_in(a, c, ls, st),
            Ok(false) => eval_in(b, c, ls, st),
        },
        Expr::Local(i) => if *i < ls.len() {
            Ok(ls[*i])
        } else {
            Err(ErrKind::Unbound)
        },
        // 局所変数の列は、束縛を積んで本体を評価し、降ろして元に戻す。列をコピーしない。
        Expr::Let(a, b) => match eval_in(a, c, ls, st) {
            Err(k) => Err(k),
            Ok(v) => {
                ls.push(v);
                let r = eval_in(b, c, ls, st);
                ls.pop();
                assert(ls@ =~= old(ls)@);
                r
            },
        },
        Expr::Forall(ty, lo, hi, body) => quant(true, ty, *lo, *hi, body, c, ls, st),
        Expr::Exists(ty, lo, hi, body) => quant(false, ty, *lo, *hi, body, c, ls, st),
        Expr::Code(a) => match eval_in(a, c, ls, st) {
            Err(k) => Err(k),
            Ok(v) => Ok(Value::Int(code_exec(&v))),
        },
        Expr::Fail(_, k) => Err(ErrKind::Failed(*k)),
        Expr::Call(g, n, k) => {
            let n = *n;
            if n > ls.len() {
                assert(call_l(*e, c@, ls@) == Err::<Seq<Value>, ErrKind>(ErrKind::Unbound));
                return Err(ErrKind::Unbound);
            }
            let ghost vs0 = ls@.subrange(ls@.len() - n, ls@.len() as int);
            let g = *g;
            if !(g < c.funcs.len() && (g < c.cur || (g == c.cur && c.bound > 0))) {
                assert(call_l(*e, c@, ls@) == Err::<Seq<Value>, ErrKind>(ErrKind::Unbound));
                return Err(ErrKind::Unbound);
            }
            let f = &c.funcs[g];
            let mut fl: Vec<Value> = Vec::new();
            let mut i = ls.len() - n;
            while i < ls.len()
                invariant
                    ls.len() - n <= i <= ls.len(),
                    n <= ls@.len(),
                    vs0 == ls@.subrange(ls@.len() - n, ls@.len() as int),
                    fl@ == ls@.subrange(ls@.len() - n, i as int),
                decreases ls.len() - i,
            {
                fl.push(ls[i]);
                i = i + 1;
                assert(fl@ =~= ls@.subrange(ls@.len() - n, i as int));
            }
            assert(fl@ =~= vs0);
            let ghost ls0 = ls@;
            let n0 = ls.len();
            let h = memo_key(g, &fl);
            assert(func_env(c@, g as nat, 0) == fenv(c.funcs@, g as nat, 0));
            // 表を引けたら、本体を評価しない。減少量の検査は呼び出し元によるので、表を引いたときも行う。
            let rs: Vec<Value> = match memo_find(&st.memo, h, g, &fl, Ghost(c.funcs@)) {
                Some((m, b)) => {
                    assert(func_env(c@, g as nat, (m + 1) as nat) == fenv(c.funcs@, g as nat, (m + 1) as nat));
                    if g == c.cur && (m as u64) + 1 >= c.bound {
                        assert(call_l(*e, c@, ls@) == Err::<Seq<Value>, ErrKind>(ErrKind::Failed(FAIL_NOT_DECREASING)));
                        return Err(ErrKind::Failed(FAIL_NOT_DECREASING));
                    }
                    match b {
                        Err(x) => {
                            assert(call_l(*e, c@, ls@) == Err::<Seq<Value>, ErrKind>(x));
                            return Err(x);
                        },
                        Ok(rs) => {
                            assert(call_l(*e, c@, ls0) == Ok::<Seq<Value>, ErrKind>(rs@));
                            rs
                        },
                    }
                },
                None => {
                    // 打ち切った評価では、残りの呼び出しも評価しない。
                    if st.aborted || st.calls == 0 || st.depth == 0 || st.stop_requested() {
                        st.aborted = true;
                        return Err(ErrKind::Unbound);
                    }
                    st.calls = st.calls - 1;
                    st.depth = st.depth - 1;
                    let ghost d0 = old(st).depth;
                    let no_t: Vec<Type> = Vec::new();
                    let no_i: Vec<i64> = Vec::new();
                    let mc = Ctx {
                        st_tys: &no_t,
                        arg_tys: &no_t,
                        pre: &no_i,
                        args: &no_i,
                        post: &no_i,
                        out: None,
                        funcs: c.funcs,
                        cur: g,
                        bound: 0,
                    };
                    assert(mc@ == func_env(c@, g as nat, 0));
                    let args = copy_values(&fl);
                    let rm = eval_in(&f.measure, &mc, &mut fl, st);
                    if st.aborted {
                        return Err(ErrKind::Unbound);
                    }
                    st.depth = st.depth + 1;
                    let m = match rm {
                        Err(x) => {
                            assert(call_l(*e, c@, ls@) == Err::<Seq<Value>, ErrKind>(x));
                            return Err(x);
                        },
                        Ok(Value::Int(m)) => m,
                        Ok(_) => {
                            assert(call_l(*e, c@, ls@) == Err::<Seq<Value>, ErrKind>(ErrKind::TypeMismatch));
                            return Err(ErrKind::TypeMismatch);
                        },
                    };
                    if m < 0 || (g == c.cur && (m as u64) + 1 >= c.bound) {
                        assert(call_l(*e, c@, ls@) == Err::<Seq<Value>, ErrKind>(ErrKind::Failed(FAIL_NOT_DECREASING)));
                        return Err(ErrKind::Failed(FAIL_NOT_DECREASING));
                    }
                    st.depth = st.depth - 1;
                    let bc = Ctx {
                        st_tys: &no_t,
                        arg_tys: &no_t,
                        pre: &no_i,
                        args: &no_i,
                        post: &no_i,
                        out: None,
                        funcs: c.funcs,
                        cur: g,
                        bound: (m as u64) + 1,
                    };
                    assert(bc@ == func_env(c@, g as nat, (m + 1) as nat));
                    assert(bc@ == fenv(c.funcs@, g as nat, (m + 1) as nat));
                    assert(fl@ == vs0);
                    let rb = eval_steps_in(&f.body, f.body.len(), &bc, &mut fl, st);
                    if st.aborted {
                        return Err(ErrKind::Unbound);
                    }
                    st.depth = st.depth + 1;
                    assert(st.depth == d0);
                    assert(f.body@.subrange(0, f.body@.len() as int) =~= f.body@);
                    match rb {
                        Err(x) => {
                            memo_add(&mut st.memo, &mut st.memo_size, h, MemoEntry { g, args, m, body: Err(x) }, Ghost(c.funcs@));
                            assert(call_l(*e, c@, ls@) == Err::<Seq<Value>, ErrKind>(x));
                            return Err(x);
                        },
                        Ok(()) => {},
                    }
                    let nr = f.rets.len();
                    if nr > fl.len() {
                        assert(call_l(*e, c@, ls@) == Err::<Seq<Value>, ErrKind>(ErrKind::Unbound));
                        return Err(ErrKind::Unbound);
                    }
                    let mut rs: Vec<Value> = Vec::new();
                    let mut j = fl.len() - nr;
                    while j < fl.len()
                        invariant
                            nr <= fl@.len(),
                            fl.len() - nr <= j <= fl.len(),
                            rs@ == fl@.subrange(fl@.len() - nr, j as int),
                        decreases fl.len() - j,
                    {
                        rs.push(fl[j]);
                        j = j + 1;
                        assert(rs@ =~= fl@.subrange(fl@.len() - nr, j as int));
                    }
                    memo_add(&mut st.memo, &mut st.memo_size, h, MemoEntry { g, args, m, body: Ok(copy_values(&rs)) }, Ghost(c.funcs@));
                    assert(call_l(*e, c@, ls0) == Ok::<Seq<Value>, ErrKind>(rs@));
                    rs
                },
            };
            let mut j = 0;
            while j < rs.len()
                invariant
                    j <= rs@.len(),
                    n0 == ls0.len(),
                    ls@ == ls0 + rs@.subrange(0, j as int),
                decreases rs.len() - j,
            {
                ls.push(rs[j]);
                j = j + 1;
                assert(ls@ =~= ls0 + rs@.subrange(0, j as int));
            }
            assert(ls@ =~= ls0 + rs@);
            let r = eval_in(k, c, ls, st);
            while ls.len() > n0
                invariant
                    n0 <= ls@.len(),
                    ls@.subrange(0, n0 as int) == ls0,
                decreases ls.len(),
            {
                ls.pop();
            }
            assert(ls@ =~= ls0);
            r
        },
    }
}

/// 列の先頭 `k` 個の評価が失敗すれば、それより長い先頭の評価も同じく失敗する。
proof fn lemma_steps_err(es: Seq<Expr>, env: Env, ls: Seq<Value>, k: int, m: int, x: ErrKind)
    requires
        0 <= k <= m <= es.len(),
        eval_steps(es.subrange(0, k), env, ls) == Err::<Seq<Value>, ErrKind>(x),
    ensures
        eval_steps(es.subrange(0, m), env, ls) == Err::<Seq<Value>, ErrKind>(x),
    decreases m - k,
{
    if m > k {
        lemma_steps_err(es, env, ls, k, m - 1, x);
        assert(es.subrange(0, m).drop_last() =~= es.subrange(0, m - 1));
    }
}

/// 本体の先頭 `n` 個の式を順に評価し、値を局所変数 `ls` に積む。結果は意味論 `eval_steps` と一致する。
/// 式ごとに再帰せずにループで評価するので、呼び出し1段で使うスタックは、本体の式の数によらない。
#[verifier::loop_isolation(false)]
fn eval_steps_in(es: &Vec<Expr>, n: usize, c: &Ctx, ls: &mut Vec<Value>, st: &mut EvalState) -> (r: Result<(), ErrKind>)
    requires
        n <= es@.len(),
        memo_ok(c.funcs@, old(st).memo@),
    ensures
        memo_ok(c.funcs@, final(st).memo@),
        stays(*old(st), *final(st)),
        c.funcs@.len() == 0 ==> final(st).aborted == old(st).aborted,
        !final(st).aborted ==> final(st).depth == old(st).depth,
        !final(st).aborted ==> match r {
            Ok(_) => eval_steps(es@.subrange(0, n as int), c@, old(ls)@) == Ok::<Seq<Value>, ErrKind>(final(ls)@),
            Err(x) => eval_steps(es@.subrange(0, n as int), c@, old(ls)@) == Err::<Seq<Value>, ErrKind>(x),
        },
    decreases c.cur, c.bound, es@, n,
{
    let ghost ls0 = ls@;
    let mut i: usize = 0;
    assert(es@.subrange(0, 0) =~= Seq::<Expr>::empty());
    while i < n
        invariant
            i <= n,
            n <= es@.len(),
            ls0 == old(ls)@,
            memo_ok(c.funcs@, st.memo@),
            stays(*old(st), *st),
            c.funcs@.len() == 0 ==> st.aborted == old(st).aborted,
            !st.aborted ==> st.depth == old(st).depth,
            !st.aborted ==> eval_steps(es@.subrange(0, i as int), c@, ls0) == Ok::<Seq<Value>, ErrKind>(ls@),
        decreases n - i,
    {
        let ghost sub = es@.subrange(0, i + 1);
        assert(sub.drop_last() =~= es@.subrange(0, i as int));
        assert(sub.last() == es@[i as int]);
        match eval_in(&es[i], c, ls, st) {
            Err(x) => {
                proof {
                    if !st.aborted {
                        lemma_steps_err(es@, c@, ls0, i + 1, n as int, x);
                    }
                }
                return Err(x);
            },
            Ok(v) => {
                ls.push(v);
            },
        }
        i = i + 1;
    }
    Ok(())
}

/// 量化を評価する。結果は意味論 `quant_l` と一致する。
#[verifier::loop_isolation(false)]
fn quant(
    all: bool,
    ty: &Type,
    lo: i64,
    hi: i64,
    body: &Expr,
    c: &Ctx,
    ls: &mut Vec<Value>,
    st: &mut EvalState,
) -> (r: Result<Value, ErrKind>)
    requires
        memo_ok(c.funcs@, old(st).memo@),
    ensures
        memo_ok(c.funcs@, final(st).memo@),
        stays(*old(st), *final(st)),
        c.funcs@.len() == 0 ==> final(st).aborted == old(st).aborted,
        !final(st).aborted ==> r == quant_l(all, *ty, *body, c@, old(ls)@, lo as int, hi as int, None),
        !final(st).aborted ==> final(st).depth == old(st).depth,
        final(ls)@ == old(ls)@,
    decreases c.cur, c.bound, body, 1int,
{
    // 束縛する値の場所を局所変数の列の末尾に積み、値を置き換えながら本体を評価する。最後に降ろして元に戻す。
    let ghost ls0 = ls@;
    let n = ls.len();
    ls.push(Value::Bool(false));
    let mut x: i128 = lo as i128;
    let mut pend: Option<ErrKind> = None;
    while x <= hi as i128
        invariant
            lo <= x,
            n == ls0.len(),
            ls@.len() == n + 1,
            ls@.subrange(0, n as int) == ls0,
            stays(*old(st), *st),
            memo_ok(c.funcs@, st.memo@),
            !st.aborted ==> st.depth == old(st).depth,
            c.funcs@.len() == 0 ==> st.aborted == old(st).aborted,
            !st.aborted ==> quant_l(all, *ty, *body, c@, ls0, x as int, hi as int, pend) == quant_l(
                all,
                *ty,
                *body,
                c@,
                ls0,
                lo as int,
                hi as int,
                None,
            ),
        decreases hi - x + 1,
    {
        ls.set(n, decode_value(ty, x as i64));
        assert(ls@ =~= ls0.push(decode(*ty, x as i64)));
        match to_bool(eval_in(body, c, ls, st)) {
            Err(k) => {
                // 打ち切った評価の結果は使わないので、残りの要素を評価しない。
                if st.aborted {
                    ls.pop();
                    assert(ls@ =~= ls0);
                    return Err(k);
                }
                if pend.is_none() {
                    pend = Some(k);
                }
            },
            Ok(b) => {
                if b != all {
                    ls.pop();
                    assert(ls@ =~= ls0);
                    return Ok(Value::Bool(b));
                }
            },
        }
        assert(ls@.subrange(0, n as int) =~= ls0);
        x = x + 1;
    }
    ls.pop();
    assert(ls@ =~= ls0);
    match pend {
        Some(k) => Err(k),
        None => Ok(Value::Bool(all)),
    }
}


/// 作業用の局所変数の列 `ls` を使って評価する。`ls` は空で渡し、空に戻る。
/// 何度も評価する呼び出し元が、列の確保を評価ごとに繰り返さないためのもの。
pub(crate) fn eval_with(e: &Expr, c: &Ctx, ls: &mut Vec<Value>, st: &mut EvalState) -> (r: Result<Value, ErrKind>)
    requires
        old(ls)@.len() == 0,
    ensures
        stays(*old(st), *final(st)),
        c.funcs@.len() == 0 ==> final(st).aborted == old(st).aborted,
        !final(st).aborted ==> r == eval_spec(*e, c@),
        final(ls)@.len() == 0,
{
    assert(ls@ =~= Seq::<Value>::empty());
    st.calls = st.max_calls;
    memo_clear(&mut st.memo);
    st.memo_size = 0;
    eval_in(e, c, ls, st)
}

/// `eval_with` の述語版。
pub(crate) fn eval_prop_with(e: &Expr, c: &Ctx, ls: &mut Vec<Value>, st: &mut EvalState) -> (r: Result<bool, ErrKind>)
    requires
        old(ls)@.len() == 0,
    ensures
        stays(*old(st), *final(st)),
        c.funcs@.len() == 0 ==> final(st).aborted == old(st).aborted,
        !final(st).aborted ==> r == prop_spec(*e, c@),
        final(ls)@.len() == 0,
{
    to_bool(eval_with(e, c, ls, st))
}

/// 述語として評価する。結果は `prop_spec` と一致する。
pub fn eval_prop(e: &Expr, c: &Ctx, st: &mut EvalState) -> (r: Result<bool, ErrKind>)
    ensures
        stays(*old(st), *final(st)),
        c.funcs@.len() == 0 ==> final(st).aborted == old(st).aborted,
        !final(st).aborted ==> r == prop_spec(*e, c@),
{
    to_bool(eval(e, c, st))
}

pub fn errkind_eq(a: &ErrKind, b: &ErrKind) -> (r: bool)
    ensures
        r == (*a == *b),
{
    match (a, b) {
        (ErrKind::Overflow, ErrKind::Overflow) => true,
        (ErrKind::TypeMismatch, ErrKind::TypeMismatch) => true,
        (ErrKind::Unbound, ErrKind::Unbound) => true,
        (ErrKind::OutOfRange(x), ErrKind::OutOfRange(y)) => *x == *y,
        (ErrKind::DivByZero, ErrKind::DivByZero) => true,
        (ErrKind::Failed(x), ErrKind::Failed(y)) => *x == *y,
        _ => false,
    }
}

} // verus!
