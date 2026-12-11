//! オプションの誤り。CLI と Ruby の拡張は、この文をそのまま利用者に示す。

#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use fmspec_api::{check, coverage, load, shrink, simulate, test_paths, to_text, Model, Session};
use serde_json::{json, Value};
use std::sync::Arc;

fn counter() -> Model {
    let n = json!({"var": 0});
    let ir = json!({
        "ir_version": 1,
        "name": "counter",
        "states": [{"name": "n", "type": {"int": {"min": 0, "max": 2}}, "initial": {"int": 0}}],
        "actions": [{"name": "inc", "guard": {"lt": [n, {"int": 2}]},
                     "updates": [{"target": 0, "expr": {"add": [n, {"int": 1}]}}]}],
        "invariants": [{"name": "small", "expr": {"le": [n, {"int": 2}]}}]
    });
    load(&ir.to_string()).unwrap()
}

fn check_error(opts: Value) -> String {
    check(&counter(), &opts, None).unwrap_err()
}

#[test]
fn condition_errors() {
    assert_eq!(check_error(json!([])), "options must be an object");
    assert_eq!(check_error(json!({"bogus": 1})), "unknown option \"bogus\"");
    assert_eq!(check_error(json!({"deadlock": 1})), "deadlock must be a boolean (1)");
    assert_eq!(
        check_error(json!({"actions": "inc"})),
        "the action option must be an array of names (\"inc\")"
    );
    assert_eq!(
        check_error(json!({"invariants": [1]})),
        "the invariant option must be an array of names ([1])"
    );
    assert_eq!(check_error(json!({"contracts": ["c"]})), "undefined contract \"c\"");
    assert_eq!(
        check_error(json!({"max_states": 0})),
        "max_states must be an integer of at least 1 (0)"
    );
    assert_eq!(
        check_error(json!({"certificate": 1})),
        "certificate must be a boolean (1)"
    );
    assert_eq!(
        check_error(json!({"symmetry": "on"})),
        "symmetry must be a boolean (\"on\")"
    );
    assert_eq!(
        check_error(json!({"max_depth": -1})),
        "max_depth must be an integer of at least 0 (-1)"
    );
    assert_eq!(
        check_error(json!({"max_time_ms": 1.5})),
        "max_time_ms must be an integer of at least 0 (1.5)"
    );
    let ok = check(
        &counter(),
        &json!({"deadlock": null, "actions": null, "max_states": null, "max_depth": null, "max_time_ms": null}),
        None,
    )
    .unwrap();
    assert_eq!(ok["status"], "verified", "{ok}");
}

#[test]
fn each_function_accepts_only_its_keys() {
    let m = counter();
    let err = simulate(&m, &json!({"max_states": 1}), None).unwrap_err();
    assert_eq!(err, "unknown option \"max_states\"");
    let err = simulate(&m, &json!({"traces": -1}), None).unwrap_err();
    assert_eq!(err, "traces must be an integer of at least 1 (-1)");
    // shrink は検査条件をトレースから読むので、検査条件のキーも受け付けない。
    let err = shrink(&m, "{}", &json!({"deadlock": true}), None).unwrap_err();
    assert_eq!(err, "unknown option \"deadlock\"");
    let err = shrink(&m, "{}", &json!(1), None).unwrap_err();
    assert_eq!(err, "options must be an object");
    let err = coverage(&m, &json!({"seen": {"edges": []}}), None).unwrap_err();
    assert_eq!(err, "unknown key \"edges\" in seen");
    // セッションの照合はデッドロックを検査しないので、deadlock は受け付けない。
    // 検査条件のうち、受け付けるキーの型の誤りは報告する。
    for deadlock in [json!(true), json!("yes")] {
        let err = Session::new(Arc::new(counter()), &json!({"deadlock": deadlock}))
            .err()
            .unwrap();
        assert_eq!(err, "unknown option \"deadlock\"");
    }
    let err = Session::new(Arc::new(counter()), &json!({"invariants": "small"}))
        .err()
        .unwrap();
    assert!(
        err.starts_with("the invariant option must be an array of names"),
        "{err}"
    );
    // カバレッジとテスト経路のグラフは、対象の操作だけで決まる。不変条件、遷移契約、デッドロックは使わない。
    for key in ["invariants", "contracts", "deadlock"] {
        let opts = json!({ key: null });
        assert_eq!(
            coverage(&m, &opts, None).unwrap_err(),
            format!("unknown option {key:?}")
        );
        assert_eq!(
            test_paths(&m, &opts, None).unwrap_err(),
            format!("unknown option {key:?}")
        );
    }
    assert_eq!(
        coverage(&m, &json!({"actions": ["inc"]}), None).unwrap()["status"],
        "ok"
    );
    assert_eq!(
        test_paths(&m, &json!({"actions": ["inc"]}), None).unwrap()["status"],
        "ok"
    );
}

#[test]
fn usage_errors_have_the_shape_of_a_result() {
    let text = to_text(check(&counter(), &json!({"bogus": 1}), None));
    assert_eq!(text, r#"{"message":"unknown option \"bogus\"","status":"usage_error"}"#);
}

#[test]
fn option_errors_are_found_before_the_search() {
    // 探索は状態を取り出すごとに中断要求を確かめる。誤った指定なら、探索を始めずに誤りを返す。
    // 探索は評価のスレッドで動くので、数えるのは `Sync` な値にする。
    let asked = std::sync::atomic::AtomicUsize::new(0);
    let interrupt = || {
        asked.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        false
    };
    for opts in [json!({"certificate": 1}), json!({"certificate": "yes", "max_depth": 1})] {
        let err = check(&counter(), &opts, Some(&interrupt)).unwrap_err();
        assert!(err.starts_with("certificate must be a boolean"), "{err}");
    }
    assert_eq!(asked.load(std::sync::atomic::Ordering::Relaxed), 0);
    // 正しい指定なら探索する。
    check(&counter(), &json!({"certificate": true}), Some(&interrupt)).unwrap();
    assert!(asked.load(std::sync::atomic::Ordering::Relaxed) > 0);
}
