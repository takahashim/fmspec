//! 結果の人間向けの表示。CLI と、Ruby の `Fmspec::Result#to_s` が使う。

use serde_json::{json, Value};
use std::fmt::Write;

fn plain(v: &Value) -> String {
    match v {
        Value::String(s) => s.clone(),
        other => other.to_string(),
    }
}

fn pairs(v: &Value) -> String {
    match v.as_object() {
        Some(map) => map
            .iter()
            .map(|(k, v)| format!("{k}: {}", plain(v)))
            .collect::<Vec<_>>()
            .join(", "),
        None => plain(v),
    }
}

fn error_text(e: &Value) -> String {
    match e["kind"].as_str() {
        Some("overflow") => "signed 64-bit integer overflow".to_string(),
        Some("out_of_range") => {
            let range = match e["type"]["int"].as_object() {
                Some(r) => format!(", outside the type {}..{}", r["min"], r["max"]),
                None => String::new(),
            };
            format!("out-of-range update (value {}{range})", e["value"])
        }
        Some("type_mismatch") => "type mismatch".to_string(),
        Some("unbound") => "unbound reference".to_string(),
        Some("division_by_zero") => "division by zero".to_string(),
        Some("none") => "unwrapping an empty option".to_string(),
        Some("missing_key") => "reading a key that is not in the map".to_string(),
        Some("index_out_of_range") => "list index out of range".to_string(),
        Some("full") => "appending to a full list".to_string(),
        Some("empty") => "taking from an empty list".to_string(),
        Some("not_in_domain") => "value outside the domain".to_string(),
        Some("not_decreasing") => "the measure of a recursive function does not decrease".to_string(),
        _ => e.to_string(),
    }
}

fn property_text(p: &Value) -> String {
    if let Some(kind) = p["violation"].as_str() {
        return match kind {
            "invariant" => format!("violation of invariant {}", plain(&p["name"])),
            "contract" => format!("violation of contract {}", plain(&p["name"])),
            _ => "non-terminal deadlock".to_string(),
        };
    }
    let error = error_text(&p["error"]);
    match p["site"].as_str() {
        Some("invariant") => format!("evaluation error in invariant {}: {error}", plain(&p["name"])),
        Some("contract") => format!("evaluation error in contract {}: {error}", plain(&p["name"])),
        Some("terminal") => format!("evaluation error in the terminal condition: {error}"),
        Some(site) => {
            let mut args = pairs(&p["args"]);
            let choices = pairs(&p["choices"]);
            if !choices.is_empty() {
                args = if args.is_empty() {
                    format!("choices {choices}")
                } else {
                    format!("{args}; choices {choices}")
                };
            }
            let place = match site {
                "guard" => "guard".to_string(),
                "output" => "output expression".to_string(),
                _ => format!("update expression ({})", plain(&p["target"])),
            };
            format!(
                "evaluation error in {place} of action {}({args}): {error}",
                plain(&p["action"])
            )
        }
        None => p.to_string(),
    }
}

/// 詳細化の検査のトレースでは、写した抽象モデルの状態も示す。
fn abstract_text(v: &Value) -> String {
    match v {
        Value::Null => String::new(),
        v => format!(" (abstract {})", pairs(v)),
    }
}

fn trace_text(out: &mut String, trace: &Value) {
    let _ = writeln!(
        out,
        "  initial state {}{}",
        pairs(&trace["initial"]),
        trace.get("initial_abstract").map(abstract_text).unwrap_or_default()
    );
    let Some(steps) = trace["steps"].as_array() else {
        return;
    };
    for (i, st) in steps.iter().enumerate() {
        let mut line = format!("  {}. {}({})", i + 1, plain(&st["action"]), pairs(&st["args"]));
        let choices = pairs(&st["choices"]);
        if !choices.is_empty() {
            let _ = write!(line, " choices {choices}");
        }
        if let Some(v) = st["output"].get("value") {
            let _ = write!(line, " output {}", plain(v));
        }
        let _ = writeln!(
            out,
            "{line} → {}{}",
            pairs(&st["state"]),
            st.get("abstract").map(abstract_text).unwrap_or_default()
        );
    }
    let _ = writeln!(out, "  ({} steps)", steps.len());
}

/// 詳細化の検査の主張。具体モデルの評価エラーは、安全性の検査と同じ形で示す。
fn refinement_property(p: &Value) -> String {
    match p["violation"].as_str() {
        Some("initial" | "step" | "mapping") => plain(&p["message"]),
        _ => property_text(p),
    }
}

/// `inconclusive` の理由（`reason`）の文。キーの名前は括弧に添える。知らない理由はキーの名前のまま示す。
fn reason_text(reason: &Value) -> String {
    match reason.as_str() {
        Some("max_states") => "reached the state limit (max_states)".to_string(),
        Some("max_depth") => "stopped the search at the depth limit (max_depth)".to_string(),
        Some("max_time_ms") => "reached the time limit (max_time_ms)".to_string(),
        Some("max_check_cost") => {
            "the estimated cost of checking the evidence exceeds the evaluation limit (max_check_cost)".to_string()
        }
        Some("interrupted") => "stopped by an interrupt request (interrupted)".to_string(),
        Some("eval_budget") => {
            "the depth or number of function calls exceeded the evaluation budget (eval_budget)".to_string()
        }
        Some("abstract_failed") => {
            "enumerating the transitions of the abstract model failed to evaluate on the mapped state (abstract_failed)"
                .to_string()
        }
        _ => plain(reason),
    }
}

fn status(body: &Value) -> &str {
    body["status"].as_str().unwrap_or("?")
}

/// 詳細化の検査の結果か。
fn is_refinement(body: &Value) -> bool {
    body.get("refinement").is_some()
}

/// 1行目（見出し）。モデルのない結果（`usage_error`、`invalid_model` など）では `None`。
fn headline(body: &Value) -> Option<String> {
    let refinement = is_refinement(body);
    let model = if refinement {
        format!(
            "{} ({} → {})",
            plain(&body["refinement"]),
            plain(&body["concrete"]),
            plain(&body["abstract"])
        )
    } else {
        plain(&body["model"])
    };
    let property = || {
        if refinement {
            refinement_property(&body["property"])
        } else {
            property_text(&body["property"])
        }
    };
    let line = match status(body) {
        "refines" => format!("Refines: {model}"),
        "not_refines" => format!("NotRefines: {model} / {}", property()),
        "valid" => format!("Valid: {model}"),
        "verified" => format!("Verified: {model}"),
        "sampled" => format!("Sampled: {model} (no claim of exhaustiveness)"),
        "violated" => format!("Violated: {model} / {}", property()),
        "error" => format!("Error: {model} / {}", property()),
        "inconclusive" => format!("Inconclusive: {model}"),
        "internal_error" => format!("InternalError: {model}"),
        "rejected" => format!("Rejected: {model}"),
        _ if body.get("model").is_none() && !refinement => return None,
        other => format!("{other}: {model}"),
    };
    Some(line)
}

fn reason_section(body: &Value, out: &mut String) {
    if let Some(reason) = body.get("reason").filter(|_| status(body) == "inconclusive") {
        let _ = writeln!(out, "  reason for stopping: {}", reason_text(reason));
    }
}

fn other_model_section(body: &Value, out: &mut String) {
    // 読めなかった証拠（unreadable）は扱っていない。その digest は拒否の理由の文が示す。
    let unreadable = body["rejected"]["reason"] == json!("unreadable");
    if let Some(digest) = body.get("evidence_model_digest").filter(|_| !unreadable) {
        let _ = writeln!(
            out,
            "  evidence for another model was used with this model by request (evidence digest: {})",
            plain(digest)
        );
    }
}

fn summary_section(body: &Value, out: &mut String) {
    if status(body) == "valid" && !is_refinement(body) {
        let _ = writeln!(
            out,
            "  state variables {}, actions {}, invariants {}, contracts {}",
            body["states"], body["actions"], body["invariants"], body["contracts"]
        );
    }
}

fn source_section(body: &Value, out: &mut String) {
    if let Some(source) = body["property"]["source"].as_object() {
        let _ = writeln!(out, "  defined at: {}:{}", plain(&source["file"]), source["line"]);
    }
}

fn trace_section(body: &Value, out: &mut String) {
    if body.get("trace").is_some() {
        trace_text(out, &body["trace"]);
    }
}

/// `key` の項目の `message` と、`fields` のうち `null` でない項目。
fn detail_section(body: &Value, out: &mut String, key: &str, label: &str, fields: &[&str]) {
    let Some(detail) = body.get(key) else {
        return;
    };
    let _ = writeln!(out, "  {label}: {}", plain(&detail["message"]));
    for field in fields {
        if let Some(v) = detail.get(*field).filter(|v| !v.is_null()) {
            let _ = writeln!(out, "    {field}: {}", pairs(v));
        }
    }
}

fn rejected_section(body: &Value, out: &mut String) {
    detail_section(
        body,
        out,
        "rejected",
        "reason for rejection",
        &["state", "action", "invariant", "contract", "step"],
    );
}

fn inconsistency_section(body: &Value, out: &mut String) {
    detail_section(
        body,
        out,
        "inconsistency",
        "inconsistency",
        &["action", "state", "encoded_state"],
    );
}

fn message_section(body: &Value, out: &mut String) {
    if let Some(message) = body.get("message") {
        let _ = writeln!(out, "  {}", plain(message));
    }
}

fn shrink_section(body: &Value, out: &mut String) {
    if let Some(n) = body.get("original_steps") {
        let _ = writeln!(out, "  {n} steps before shrinking");
    }
    if let Some(shrink) = body.get("shrink").filter(|s| s["complete"] != json!(true)) {
        let _ = writeln!(
            out,
            "  shrinking stopped ({}, {} candidates tried); the result is not necessarily a local minimum",
            plain(&shrink["limit"]),
            shrink["attempts"]
        );
    }
}

fn certificate_section(body: &Value, out: &mut String) {
    if let Some(n) = body.get("certificate_states") {
        let checked = if matches!(status(body), "verified" | "refines") {
            " (accepted by the gate)"
        } else {
            ""
        };
        let _ = writeln!(out, "  certificate states: {n}{checked}");
    }
}

fn simulation_section(body: &Value, out: &mut String) {
    if let Some(sim) = body.get("simulation") {
        let _ = writeln!(
            out,
            "  simulation: seed {}, traces {}/{}, steps {} ({})",
            sim["seed"],
            sim["completed_traces"],
            sim["traces"],
            sim["steps"],
            plain(&sim["prng"])
        );
    }
}

fn search_section(body: &Value, out: &mut String) {
    if let Some(search) = body.get("search") {
        let complete = if search["complete"] == json!(true) {
            "complete"
        } else {
            "incomplete"
        };
        let _ = writeln!(
            out,
            "  search: {complete}, visited states {}, transitions {} (reported by the searcher)",
            search["visited_states"], search["transitions"]
        );
    }
}

/// 見出しに続く行。この順に示し、各節は対応する項目がなければ何も書かない。
const SECTIONS: [fn(&Value, &mut String); 12] = [
    reason_section,
    other_model_section,
    summary_section,
    source_section,
    trace_section,
    rejected_section,
    inconsistency_section,
    message_section,
    shrink_section,
    certificate_section,
    simulation_section,
    search_section,
];

pub fn human(body: &Value) -> String {
    let mut out = String::new();
    let Some(headline) = headline(body) else {
        // モデルのない結果は、CLI の標準エラー出力と同じく status と message を示す。
        let _ = writeln!(out, "{}: {}", status(body), plain(&body["message"]));
        return out;
    };
    let _ = writeln!(out, "{headline}");
    for section in SECTIONS {
        section(body, &mut out);
    }
    out
}

#[cfg(test)]
mod tests {
    #![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

    use super::error_text;
    use fmspec_core::kernel::eval::ErrKind;
    use fmspec_core::value::source::{
        FAIL_EMPTY, FAIL_FULL, FAIL_INDEX, FAIL_MISSING_KEY, FAIL_NONE, FAIL_NOT_IN_DOMAIN,
    };
    use fmspec_ir::{error_to_json, load};
    use serde_json::json;

    /// `ErrKind` のすべての種類。種類を足したら、ここと `error_text` に足す（`match` が網羅を強いる）。
    fn every_error() -> Vec<ErrKind> {
        let kinds = vec![
            ErrKind::Overflow,
            ErrKind::TypeMismatch,
            ErrKind::Unbound,
            ErrKind::OutOfRange(5),
            ErrKind::DivByZero,
            ErrKind::Failed(FAIL_NONE),
            ErrKind::Failed(FAIL_MISSING_KEY),
            ErrKind::Failed(FAIL_INDEX),
            ErrKind::Failed(FAIL_FULL),
            ErrKind::Failed(FAIL_EMPTY),
            ErrKind::Failed(FAIL_NOT_IN_DOMAIN),
        ];
        for k in &kinds {
            match k {
                ErrKind::Overflow
                | ErrKind::TypeMismatch
                | ErrKind::Unbound
                | ErrKind::OutOfRange(_)
                | ErrKind::DivByZero
                | ErrKind::Failed(_) => {}
            }
        }
        kinds
    }

    /// `error_to_json` が書くすべての種類に、`error_text` の文がある（JSONの文字列のまま示さない）。
    #[test]
    fn every_error_kind_has_a_text() {
        let ir = json!({
            "ir_version": 1,
            "name": "m",
            "states": [{"name": "x", "type": {"int": {"min": 0, "max": 1}}, "initial": {"int": 0}}],
            "actions": []
        });
        let m = load(&ir.to_string()).unwrap();
        for kind in every_error() {
            let e = error_to_json(&m, &kind, None);
            assert_ne!(error_text(&e), e.to_string(), "{kind:?}");
        }
    }
}
