//! 上限のない応答（`leads_to`）の反例探索（docs/plans/liveness.md の段階1）。
//!
//! 到達可能な状態と遷移のグラフ（`fmspec_search::explore`）の上で、公平な反例（lasso か、有限の実行）を探す。
//! 探索器の報告であり、判定ゲートを通さず、`Verified` などの判定も返さない。

use crate::options::{deadline, max_states, options_only};
use crate::report::inconsistency_report;
use crate::Interrupt;
use fmspec_core::kernel::semantics::Conditions;
use fmspec_ir::{args_to_json, state_to_json, Model};
use fmspec_search::{explore, leads_to, GraphOptions, LeadsTo};
use serde_json::{json, Value};

/// 不変条件 `name` だけを対象にする検査条件。
fn only_invariant(model: &Model, name: &str, what: &str) -> Result<Conditions, String> {
    let n = model.names.invariants.len();
    let i = model
        .names
        .invariant_index(name)
        .ok_or_else(|| format!("{what} {name:?} is not among the invariants"))?;
    let mut c = crate::options::conditions(model, &serde_json::Map::new())?;
    c.invariants = vec![false; n];
    c.invariants[i] = true;
    c.contracts = vec![false; c.contracts.len()];
    c.deadlock = false;
    Ok(c)
}

/// `trigger` と `response`（述語を式にした不変条件の名前）、`fair`（弱公平な操作の名前の配列）、`max_states`、
/// `max_time_ms` を受け取る。結果の `status` は `counterexample`、`no_counterexample`（グラフを集めきり、公平な反例がない。
/// 検証済みの主張ではない）、`unknown`（グラフを集めきれなかった）のどれか。
pub fn liveness(model: &Model, opts: &Value, interrupt: Interrupt) -> Result<Value, String> {
    crate::stack::evaluate_watched(interrupt, || {
        let map = options_only(opts, &["trigger", "response", "fair", "max_states", "max_time_ms"])?;
        let name = |key: &str| -> Result<&str, String> {
            map.get(key)
                .and_then(Value::as_str)
                .ok_or_else(|| format!("{key} must be the name of an invariant"))
        };
        let trigger = only_invariant(model, name("trigger")?, "trigger")?;
        let response = only_invariant(model, name("response")?, "response")?;
        let mut fair = Vec::new();
        for v in map.get("fair").and_then(Value::as_array).map_or(&[][..], Vec::as_slice) {
            let n = v.as_str().ok_or("fair must be an array of action names")?;
            fair.push(
                model
                    .names
                    .action_index(n)
                    .ok_or_else(|| format!("fair names an action {n:?} that does not exist"))?,
            );
        }
        let cond = crate::options::conditions(model, &serde_json::Map::new())?;
        let eval = crate::options::eval_budget(map)?;
        let limits = GraphOptions {
            max_states: max_states(map)?,
            interrupt: interrupt.map(|f| f as &dyn Fn() -> bool),
            deadline: deadline(map)?,
            eval,
        };
        let g = explore(model.checked(), &cond, &limits);
        if let Some(inconsistency) = &g.inconsistency {
            return Ok(inconsistency_report(model, inconsistency));
        }
        let found = leads_to(model.checked(), &g, &trigger, &response, &fair, &eval);
        let step = |k: usize| {
            let e = &g.edges[k];
            let (args, choices) = args_to_json(model, e.action, &e.args);
            let state = e.to.map(|t| state_to_json(model, &g.states[t]));
            json!({
                "action": model.names.actions[e.action].name,
                "args": args,
                "choices": choices,
                "state": state,
            })
        };
        Ok(match found {
            LeadsTo::NoCounterexample => json!({"status": "no_counterexample", "complete": true}),
            LeadsTo::Unknown => json!({"status": "unknown", "complete": g.complete}),
            LeadsTo::Counterexample(c) => json!({
                "status": "counterexample",
                "initial": state_to_json(model, &g.states[c.initial]),
                "steps": c.prefix.iter().chain(&c.cycle).map(|&k| step(k)).collect::<Vec<_>>(),
                "loop_start": if c.cycle.is_empty() { Value::Null } else { json!(c.prefix.len()) },
            }),
        })
    })
}
