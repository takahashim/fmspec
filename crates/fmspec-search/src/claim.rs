//! 状態と遷移の性質を検査し、違反の主張を作る。幅優先探索とシミュレーションで共有する。

use crate::budget::{EvalBudget, Exhausted};
use fmspec_core::kernel::checked::CheckedModel;
use fmspec_core::kernel::eval::ErrKind;
use fmspec_core::kernel::evidence::Claim;
use fmspec_core::kernel::semantics::Conditions;
use fmspec_core::kernel::step::Transition;

/// 検査条件の選択 `mask` で、`i` 番目が対象か。範囲外は対象外とする。
pub(crate) fn selected(mask: &[bool], i: usize) -> bool {
    mask.get(i).copied().unwrap_or(false)
}

/// 性質の検査結果を主張にする。評価エラーなら `failed`、偽なら `violated` である。
fn property_claim(
    index: usize,
    value: Result<bool, ErrKind>,
    violated: fn(usize) -> Claim,
    failed: fn(usize, ErrKind) -> Claim,
) -> Claim {
    match value {
        Err(e) => failed(index, e),
        Ok(_) => violated(index),
    }
}

/// 状態 `s` が満たさない不変条件の主張。すべて満たせば `None`。
/// 以下の関数は、評価の予算 `budget` が尽きたら `Exhausted` を返す。
pub(crate) fn invariant_claim(
    model: &CheckedModel,
    cond: &Conditions,
    s: &Vec<i64>,
    budget: &EvalBudget,
) -> Result<Option<Claim>, Exhausted> {
    let found = budget.run(|st| model.invariants(cond, s, st))?;
    Ok(found.map(|(i, v)| property_claim(i, v, Claim::Invariant, Claim::InvariantError)))
}

/// 状態 `pre` からの操作 `action` の遷移 `t` が満たさない遷移契約の主張。すべて満たせば `None`。
pub(crate) fn contract_claim(
    model: &CheckedModel,
    cond: &Conditions,
    action: usize,
    pre: &Vec<i64>,
    t: &Transition,
    budget: &EvalBudget,
) -> Result<Option<Claim>, Exhausted> {
    let found = budget.run(|st| model.contracts(cond, action, pre, &t.args, &t.state, &t.output, st))?;
    Ok(found.map(|(k, v)| property_claim(k, v, Claim::Contract, Claim::ContractError)))
}

/// 有効な遷移のない状態 `s` が終端でなければ、デッドロックの主張。終端なら `None`。
pub(crate) fn deadlock_claim(
    model: &CheckedModel,
    s: &Vec<i64>,
    budget: &EvalBudget,
) -> Result<Option<Claim>, Exhausted> {
    Ok(match budget.run(|st| model.terminal(s, st))? {
        Ok(true) => None,
        Ok(false) => Some(Claim::Deadlock),
        Err(e) => Some(Claim::TerminalError(e)),
    })
}
