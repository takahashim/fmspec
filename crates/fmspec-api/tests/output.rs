//! 結果のJSONの項目と、人間向けの表示。CLI と Ruby の `Fmspec::Result` は、どちらもそのまま使う。
//!
//! 違反のトレースと `Sampled` の表示は crates/fmspec-cli/tests/cli.rs が、
//! 証明書つきの `Verified` の表示は test/check_test.rb が固定している。ここではそれ以外を固定する。

#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use fmspec_api::{
    check, describe, human, load, replay, replay_with, shrink, simulate, to_text, verify_certificate, Model,
};
use serde_json::{json, Value};

/// 支払い回数 `charges`（0..2）。`pay(id)` は内部選択 `ok` が真なら1回増やし、
/// success か forbidden を返す。`double` は2回増やす。
fn orders() -> Model {
    let charges = json!({"var": 0});
    let ok = json!({"choice": 0});
    let answer = |v: &str| json!({"enum": {"type": "answer", "variant": v}});
    let ir = json!({
        "ir_version": 1,
        "name": "orders",
        "enums": [{"name": "answer", "variants": ["success", "forbidden"]}],
        "states": [
            {"name": "charges", "type": {"int": {"min": 0, "max": 2}}, "initial": {"int": 0}},
            {"name": "open", "type": {"bool": {}}, "initial": {"bool": true}}
        ],
        "actions": [
            {"name": "pay", "params": [{"name": "id", "type": {"int": {"min": 0, "max": 1}}}],
             "choices": [{"name": "ok", "type": {"bool": {}}}],
             "guard": {"lt": [charges, {"int": 2}]},
             "updates": [{"target": 0, "expr": {"ite": [ok, {"add": [charges, {"int": 1}]}, charges]}}],
             "output": {"type": {"enum": "answer"}, "expr": {"ite": [ok, answer("success"), answer("forbidden")]}}},
            {"name": "double", "updates": [{"target": 0, "expr": {"add": [charges, {"int": 2}]}}]}
        ],
        "invariants": [{"name": "single", "expr": {"le": [charges, {"int": 1}]}}]
    });
    load(&ir.to_string()).unwrap()
}

fn keys(body: &Value) -> Vec<&str> {
    body.as_object().unwrap().keys().map(String::as_str).collect()
}

/// 不変条件を外し、pay だけを対象にすると、到達できる3状態で成り立つ。
fn pay_only() -> Value {
    json!({"actions": ["pay"], "invariants": []})
}

#[test]
fn each_kind_of_result_has_its_own_set_of_keys() {
    let m = orders();
    let identity = ["engine_version", "model", "model_digest", "status"];
    let judged = [
        "conditions",
        "engine_version",
        "ir_version",
        "model",
        "model_digest",
        "status",
    ];
    let with = |base: &[&'static str], extra: &[&'static str]| {
        let mut all: Vec<&str> = base.iter().chain(extra).copied().collect();
        all.sort_unstable();
        all
    };

    let mut opts = pay_only();
    opts["certificate"] = json!(true);
    let verified = check(&m, &opts, None).unwrap();
    assert_eq!(
        keys(&verified),
        with(
            &judged,
            &["certificate", "certificate_states", "gate", "search", "strategy"]
        )
    );
    let violated = check(&m, &json!({"actions": ["pay"]}), None).unwrap();
    assert_eq!(
        keys(&violated),
        with(&judged, &["gate", "property", "search", "strategy", "trace"])
    );
    assert_eq!(violated["property"]["source"], Value::Null);
    let limited = check(&m, &json!({"max_states": 1}), None).unwrap();
    assert_eq!(keys(&limited), with(&judged, &["gate", "reason", "search", "strategy"]));
    let sampled = simulate(&m, &pay_only(), None).unwrap();
    assert_eq!(keys(&sampled), with(&judged, &["simulation", "strategy"]));

    // 提示された証拠の検査は探索をしないので、search、gate、strategy を付けない。
    let cert = verified["certificate"].to_string();
    let again = verify_certificate(&m, &cert, &pay_only(), None).unwrap();
    assert_eq!(keys(&again), with(&judged, &["certificate_states"]));
    let replayed = replay(&m, &violated["trace"].to_string());
    assert_eq!(keys(&replayed), with(&judged, &["property", "trace"]));
    let shrunk = shrink(&m, &violated["trace"].to_string(), &json!({}), None).unwrap();
    assert_eq!(
        keys(&shrunk),
        with(&judged, &["original_steps", "property", "shrink", "trace"])
    );

    // 読めない証拠には、読めていない検査条件を付けない。
    for unreadable in [
        replay(&m, "{}"),
        verify_certificate(&m, "[]", &json!({}), None).unwrap(),
        shrink(&m, "not json", &json!({}), None).unwrap(),
    ] {
        assert_eq!(keys(&unreadable), with(&identity, &["rejected"]), "{unreadable}");
        assert_eq!(unreadable["status"], "rejected");
        assert_eq!(unreadable["rejected"]["reason"], "unreadable");
        assert!(unreadable["rejected"]["message"].is_string(), "{unreadable}");
    }
}

#[test]
fn results_read_as_text() {
    let m = orders();
    assert_eq!(
        human(&describe(&m)),
        "Valid: orders\n  state variables 2, actions 2, invariants 1, contracts 0\n"
    );
    assert_eq!(
        human(&check(&m, &json!({"max_states": 1}), None).unwrap()),
        "Inconclusive: orders\n  reason for stopping: reached the state limit (max_states)\n  \
         search: incomplete, visited states 1, transitions 2 (reported by the searcher)\n"
    );
    // 打ち切りの理由は、理由ごとの文で示す。キーの名前は括弧に添える。
    for (reason, text) in [
        ("max_depth", "stopped the search at the depth limit (max_depth)"),
        ("max_time_ms", "reached the time limit (max_time_ms)"),
        (
            "max_check_cost",
            "the estimated cost of checking the evidence exceeds the evaluation limit (max_check_cost)",
        ),
        ("interrupted", "stopped by an interrupt request (interrupted)"),
        (
            "abstract_failed",
            "enumerating the transitions of the abstract model failed to evaluate on the mapped state (abstract_failed)",
        ),
    ] {
        let body = json!({"status": "inconclusive", "model": "m", "reason": reason});
        assert_eq!(human(&body), format!("Inconclusive: m\n  reason for stopping: {text}\n"));
    }
    // モデルのない結果（オプションの誤りなど）は、status と message を1行で示す。
    let usage = serde_json::from_str::<Value>(&to_text(check(&m, &json!({"bogus": 1}), None))).unwrap();
    assert_eq!(human(&usage), "usage_error: unknown option \"bogus\"\n");
    assert_eq!(
        human(&json!({"status": "invalid_model", "message": "m.json: is broken"})),
        "invalid_model: m.json: is broken\n"
    );

    // 内部選択と出力のあるトレース。縮小しても短くならない。
    let violated = check(&m, &json!({"actions": ["pay"]}), None).unwrap();
    let trace = "  initial state charges: 0, open: true\n\
                 \x20 1. pay(id: 0) choices ok: true output success → charges: 1, open: true\n\
                 \x20 2. pay(id: 0) choices ok: true output success → charges: 2, open: true\n\
                 \x20 (2 steps)\n";
    let shrunk = shrink(&m, &violated["trace"].to_string(), &json!({}), None).unwrap();
    assert_eq!(
        human(&shrunk),
        format!("Violated: orders / violation of invariant single\n{trace}  2 steps before shrinking\n")
    );

    // 主張を差し替えたトレースは拒否する。拒否してもトレースは示す。
    let mut forged = violated["trace"].clone();
    forged["claim"] = json!({"violation": "deadlock"});
    assert_eq!(
        human(&replay(&m, &forged.to_string())),
        format!("Rejected: orders\n{trace}  reason for rejection: the claimed event does not happen at the end of the trace\n")
    );

    // 拒否した証明書は、拒否の理由の状態と操作を示し、受理したとは書かない。
    let mut opts = pay_only();
    opts["certificate"] = json!(true);
    let mut cert = check(&m, &opts, None).unwrap()["certificate"].clone();
    cert["states"].as_array_mut().unwrap().pop();
    let rejected = verify_certificate(&m, &cert.to_string(), &pay_only(), None).unwrap();
    assert_eq!(
        human(&rejected),
        "Rejected: orders\n\
         \x20 reason for rejection: a successor of a state in the certificate is not in the certificate\n\
         \x20   state: charges: 1, open: true\n\
         \x20   action: pay\n\
         \x20 certificate states: 2\n"
    );
    assert_eq!(
        human(&replay(&m, "{}")),
        "Rejected: orders\n  reason for rejection: unsupported trace_version (supported: 1)\n"
    );
}

#[test]
fn every_kind_of_property_reads_as_text() {
    let headline = |status: &str, property: Value| {
        let text = human(&json!({"status": status, "model": "m", "property": property}));
        text.lines().next().unwrap().to_string()
    };
    let int = json!({"int": {"min": 0, "max": 2}});
    let cases = [
        (
            "violated",
            json!({"violation": "contract", "name": "kept"}),
            "Violated: m / violation of contract kept",
        ),
        (
            "violated",
            json!({"violation": "deadlock"}),
            "Violated: m / non-terminal deadlock",
        ),
        (
            "error",
            json!({"site": "invariant", "name": "small", "error": {"kind": "division_by_zero"}}),
            "Error: m / evaluation error in invariant small: division by zero",
        ),
        (
            "error",
            json!({"site": "contract", "name": "kept", "error": {"kind": "overflow"}}),
            "Error: m / evaluation error in contract kept: signed 64-bit integer overflow",
        ),
        (
            "error",
            json!({"site": "terminal", "error": {"kind": "none"}}),
            "Error: m / evaluation error in the terminal condition: unwrapping an empty option",
        ),
        (
            "error",
            json!({"site": "guard", "action": "pay", "args": {}, "choices": {"ok": true},
                   "error": {"kind": "missing_key"}}),
            "Error: m / evaluation error in guard of action pay(choices ok: true): reading a key that is not in the map",
        ),
        (
            "error",
            json!({"site": "output", "action": "pay", "args": {"id": 0}, "choices": {"ok": false},
                   "error": {"kind": "index_out_of_range"}}),
            "Error: m / evaluation error in output expression of action pay(id: 0; choices ok: false): list index out of range",
        ),
        (
            "error",
            json!({"site": "update", "action": "double", "args": {}, "choices": {}, "target": "charges",
                   "error": {"kind": "out_of_range", "value": 3, "type": int}}),
            "Error: m / evaluation error in update expression (charges) of action double(): out-of-range update (value 3, outside the type 0..2)",
        ),
    ];
    for (status, property, expected) in cases {
        assert_eq!(headline(status, property), expected);
    }
}

#[test]
fn replaying_or_shrinking_a_trace_keeps_its_seed() {
    let m = orders();
    let found = simulate(&m, &json!({"seed": 5, "traces": 10}), None).unwrap();
    assert_eq!(found["status"], "error", "{found}");
    assert_eq!(found["trace"]["seed"], 5);
    let trace = found["trace"].to_string();
    // 再現の手がかり（seed、モデルの digest、操作列）は、再生しても縮小しても失わない。
    assert_eq!(replay(&m, &trace)["trace"]["seed"], 5);
    assert_eq!(shrink(&m, &trace, &json!({}), None).unwrap()["trace"]["seed"], 5);
    // 判定ゲートが受理しないトレースは縮小しないが、示すトレースの seed は同じである。
    let mut forged = found["trace"].clone();
    forged["claim"] = json!({"violation": "deadlock"});
    let rejected = shrink(&m, &forged.to_string(), &json!({}), None).unwrap();
    assert_eq!(rejected["status"], "rejected", "{rejected}");
    assert_eq!(rejected["trace"]["seed"], 5);
}

#[test]
fn shrinking_lowers_arguments_that_the_violation_does_not_need() {
    let m = orders();
    // pay の引数 id は遷移に効かないので、ドメインの最初の値 0 まで小さくなる。
    // 内部選択 ok は、偽にすると charges が増えず違反しないので、真のまま残る。
    let violated = check(&m, &json!({"actions": ["pay"]}), None).unwrap();
    let mut trace = violated["trace"].clone();
    for step in trace["steps"].as_array_mut().unwrap() {
        step["args"]["id"] = json!(1);
    }
    assert_eq!(replay(&m, &trace.to_string())["status"], "violated");
    let shrunk = shrink(&m, &trace.to_string(), &json!({}), None).unwrap();
    assert_eq!(shrunk["status"], "violated", "{shrunk}");
    assert_eq!(shrunk["original_steps"], 2);
    assert_eq!(shrunk["trace"]["steps"], violated["trace"]["steps"]);
    assert_eq!(
        human(&shrunk),
        "Violated: orders / violation of invariant single\n\
         \x20 initial state charges: 0, open: true\n\
         \x20 1. pay(id: 0) choices ok: true output success → charges: 1, open: true\n\
         \x20 2. pay(id: 0) choices ok: true output success → charges: 2, open: true\n\
         \x20 (2 steps)\n\
         \x20 2 steps before shrinking\n"
    );
    // 試す候補の数の上限が1なら、最初の候補（1つ目のステップの削除）だけを試して、元のトレースを返す。
    let limited = shrink(&m, &trace.to_string(), &json!({"attempts": 1}), None).unwrap();
    assert_eq!(limited["trace"]["steps"], trace["steps"]);
    // 打ち切ったことを結果に残す。結果のトレースは判定ゲートが受理したもので、status は違反のままである。
    assert_eq!(limited["status"], "violated");
    assert_eq!(
        limited["shrink"],
        json!({"attempts": 1, "complete": false, "limit": "attempts"})
    );
    assert!(
        human(&limited)
            .ends_with("  2 steps before shrinking\n  shrinking stopped (attempts, 1 candidates tried); the result is not necessarily a local minimum\n"),
        "{}",
        human(&limited)
    );
    assert_eq!(shrunk["shrink"]["complete"], true);
    // 中断要求があれば、最初の候補を試す前に打ち切る。
    let interrupted = shrink(&m, &trace.to_string(), &json!({}), Some(&|| true)).unwrap();
    assert_eq!(interrupted["status"], "violated");
    assert_eq!(interrupted["trace"]["steps"], trace["steps"]);
    assert_eq!(
        interrupted["shrink"],
        json!({"attempts": 0, "complete": false, "limit": "interrupted"})
    );
}

#[test]
fn replay_and_shrink_take_a_check_cost_and_shrink_takes_a_time_limit() {
    let m = orders();
    let violated = check(&m, &json!({"actions": ["pay"]}), None).unwrap();
    let mut trace = violated["trace"].clone();
    for step in trace["steps"].as_array_mut().unwrap() {
        step["args"]["id"] = json!(1);
    }
    let trace = trace.to_string();
    // 見積もりが上限を超えるトレースは検査せず、縮小もしない。
    for body in [
        replay_with(&m, &trace, &json!({"max_check_cost": 1})).unwrap(),
        shrink(&m, &trace, &json!({"max_check_cost": 1}), None).unwrap(),
    ] {
        assert_eq!(body["status"], "inconclusive", "{body}");
        assert_eq!(body["reason"], "max_check_cost", "{body}");
        assert_eq!(body.get("shrink"), None, "{body}");
    }
    let enough = json!({"max_check_cost": 1_000_000});
    assert_eq!(replay_with(&m, &trace, &enough).unwrap()["status"], "violated");
    let shrunk = shrink(&m, &trace, &enough, None).unwrap();
    assert_eq!(shrunk["shrink"]["complete"], true, "{shrunk}");
    // 時間の上限を過ぎていれば、最初の候補を試す前に打ち切る。結果のトレースは判定ゲートが受理したものである。
    let late = shrink(&m, &trace, &json!({"max_time_ms": 0}), None).unwrap();
    assert_eq!(late["status"], "violated");
    assert_eq!(
        late["shrink"],
        json!({"attempts": 0, "complete": false, "limit": "max_time_ms"})
    );
    // トレースの検査は区切らないので、replay は時間の上限を受け付けない。
    let err = replay_with(&m, &trace, &json!({"max_time_ms": 0})).unwrap_err();
    assert_eq!(err, "unknown option \"max_time_ms\"");
    let err = shrink(&m, &trace, &json!({"max_time_ms": -1}), None).unwrap_err();
    assert_eq!(err, "max_time_ms must be an integer of at least 0 (-1)");
}
