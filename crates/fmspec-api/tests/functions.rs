//! 再帰的な関数のモデル検査。呼び出し、減少量の検査、戻り値の型の検査、評価の予算を確かめる。

#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use fmspec_api::{check, load, replay, verify_certificate, Model};
use serde_json::{json, Value};

fn model(ir: &Value) -> Model {
    load(&ir.to_string()).unwrap_or_else(|e| panic!("cannot load the model: {e}"))
}

fn run(ir: &Value) -> Value {
    check(&model(ir), &json!({"certificate": true}), None).unwrap()
}

/// 証明書を検査し直し、トレースを再生し直す。
fn recheck(ir: &Value, result: &Value) {
    let m = model(ir);
    match result["status"].as_str().unwrap() {
        "verified" => {
            let cert = result["certificate"].to_string();
            let again = verify_certificate(&m, &cert, &json!({}), None).unwrap();
            assert_eq!(again["status"], "verified", "{again}");
        }
        "violated" | "error" => {
            let again = replay(&m, &result["trace"].to_string());
            assert_eq!(again["status"], result["status"], "{again}");
        }
        s => panic!("unexpected result {s}"),
    }
}

/// 0 から n までの和。
fn sum_to(max: i64, ret_max: i64, measure: Value) -> Value {
    json!({
        "name": "sum_to",
        "params": [{"name": "n", "type": {"int": {"min": 0, "max": max}}}],
        "returns": {"int": {"min": 0, "max": ret_max}},
        "decreases": measure,
        "body": {"ite": [
            {"eq": [{"local": "n"}, {"int": 0}]},
            {"int": 0},
            {"add": [{"local": "n"}, {"call": {"fn": "sum_to", "args": [{"sub": [{"local": "n"}, {"int": 1}]}]}}]}
        ]}
    })
}

/// 状態 `x` を 0 から `top` まで1ずつ増やすモデル。
fn counter(funcs: Value, top: i64, invariants: Value) -> Value {
    json!({
        "ir_version": 1,
        "name": "m",
        "functions": funcs,
        "states": [{"name": "x", "type": {"int": {"min": 0, "max": top}}, "initial": {"int": 0}}],
        "actions": [{
            "name": "inc", "params": [], "choices": [],
            "guard": {"lt": [{"var": 0}, {"int": top}]},
            "updates": [{"target": 0, "expr": {"add": [{"var": 0}, {"int": 1}]}}]
        }],
        "invariants": invariants
    })
}

fn call(f: &str, args: Value) -> Value {
    json!({"call": {"fn": f, "args": args}})
}

fn closed_form() -> Value {
    json!({"name": "closed_form", "expr": {"eq": [
        {"mul": [call("sum_to", json!([{"var": 0}])), {"int": 2}]},
        {"mul": [{"var": 0}, {"add": [{"var": 0}, {"int": 1}]}]}
    ]}})
}

#[test]
fn recursive_function_satisfies_its_closed_form() {
    let ir = counter(
        json!([sum_to(10, 100, json!({"local": "n"}))]),
        10,
        json!([closed_form()]),
    );
    let r = run(&ir);
    assert_eq!(r["status"], "verified", "{r}");
    assert_eq!(r["search"]["visited_states"], 11);
    recheck(&ir, &r);
}

#[test]
fn recursive_function_value_can_violate_an_invariant() {
    let small = json!({"name": "small", "expr": {"lt": [call("sum_to", json!([{"var": 0}])), {"int": 50}]}});
    let ir = counter(
        json!([sum_to(10, 100, json!({"local": "n"}))]),
        10,
        json!([closed_form(), small]),
    );
    let r = run(&ir);
    assert_eq!(r["status"], "violated", "{r}");
    assert_eq!(r["property"]["name"], "small");
    assert_eq!(r["trace"]["steps"].as_array().unwrap().len(), 10);
    recheck(&ir, &r);
}

#[test]
fn a_measure_that_does_not_decrease_is_an_error() {
    let ir = counter(json!([sum_to(10, 100, json!({"int": 5}))]), 10, json!([closed_form()]));
    let r = run(&ir);
    assert_eq!(r["status"], "error", "{r}");
    assert_eq!(r["property"]["error"], json!({"kind": "not_decreasing"}));
    recheck(&ir, &r);
}

#[test]
fn a_result_outside_the_return_type_is_an_error() {
    let ir = counter(
        json!([sum_to(10, 40, json!({"local": "n"}))]),
        10,
        json!([closed_form()]),
    );
    let r = run(&ir);
    assert_eq!(r["status"], "error", "{r}");
    assert_eq!(r["property"]["error"], json!({"kind": "not_in_domain"}));
    // sum_to(9) = 45 が初めて 40 を超える。
    assert_eq!(r["trace"]["steps"].as_array().unwrap().len(), 9);
    recheck(&ir, &r);
}

#[test]
fn an_argument_outside_the_parameter_type_is_an_error() {
    // x が 11 になると、引数が型 int(0..10) に属さない。
    let ir = counter(
        json!([sum_to(10, 100, json!({"local": "n"}))]),
        11,
        json!([closed_form()]),
    );
    let r = run(&ir);
    assert_eq!(r["status"], "error", "{r}");
    assert_eq!(r["property"]["error"], json!({"kind": "not_in_domain"}));
    recheck(&ir, &r);
}

#[test]
fn a_function_can_call_an_earlier_function() {
    let twice = json!({
        "name": "twice_sum",
        "params": [{"name": "n", "type": {"int": {"min": 0, "max": 10}}}],
        "returns": {"int": {"min": 0, "max": 200}},
        "decreases": {"int": 0},
        "body": {"mul": [call("sum_to", json!([{"local": "n"}])), {"int": 2}]}
    });
    let inv = json!({"name": "twice", "expr": {"eq": [
        call("twice_sum", json!([{"var": 0}])),
        {"mul": [{"var": 0}, {"add": [{"var": 0}, {"int": 1}]}]}
    ]}});
    let ir = counter(json!([sum_to(10, 100, json!({"local": "n"})), twice]), 10, json!([inv]));
    let r = run(&ir);
    assert_eq!(r["status"], "verified", "{r}");
    recheck(&ir, &r);
}

#[test]
fn calls_to_later_or_unknown_functions_are_rejected() {
    // 先の関数から後の関数は呼べない。
    let first = json!({
        "name": "first",
        "params": [{"name": "n", "type": {"int": {"min": 0, "max": 10}}}],
        "returns": {"int": {"min": 0, "max": 100}},
        "decreases": {"int": 0},
        "body": call("sum_to", json!([{"local": "n"}]))
    });
    let ir = counter(json!([first, sum_to(10, 100, json!({"local": "n"}))]), 10, json!([]));
    assert!(load(&ir.to_string()).is_err());
    let ir = counter(
        json!([]),
        10,
        json!([{"name": "u", "expr": {"eq": [call("nope", json!([])), {"int": 0}]}}]),
    );
    assert!(load(&ir.to_string()).is_err());
}

#[test]
fn exhausting_the_evaluation_budget_is_inconclusive() {
    // 300 段の再帰は、既定の深さの上限 256 を超える。
    let deep = json!({"name": "deep", "expr": {"ge": [call("sum_to", json!([{"int": 300}])), {"int": 0}]}});
    let ir = counter(json!([sum_to(300, 50_000, json!({"local": "n"}))]), 1, json!([deep]));
    let r = run(&ir);
    assert_eq!(r["status"], "inconclusive", "{r}");
}

#[test]
fn the_evaluation_budget_can_be_raised_or_lowered() {
    let deep = json!({"name": "deep", "expr": {"ge": [call("sum_to", json!([{"int": 300}])), {"int": 0}]}});
    let ir = counter(json!([sum_to(300, 50_000, json!({"local": "n"}))]), 1, json!([deep]));
    let m = model(&ir);
    let r = check(&m, &json!({"certificate": true, "max_eval_depth": 400}), None).unwrap();
    assert_eq!(r["status"], "verified", "{r}");
    let again = verify_certificate(&m, &r["certificate"].to_string(), &json!({"max_eval_depth": 400}), None).unwrap();
    assert_eq!(again["status"], "verified", "{again}");
    // 既定の予算では、同じ証明書も検査を終えられない。
    let short = verify_certificate(&m, &r["certificate"].to_string(), &json!({}), None).unwrap();
    assert_eq!(short["status"], "inconclusive", "{short}");
    assert_eq!(short["reason"], "eval_budget", "{short}");
    let r = check(&m, &json!({"max_eval_calls": 100, "max_eval_depth": 400}), None).unwrap();
    assert_eq!(r["status"], "inconclusive", "{r}");
    assert_eq!(r["reason"], "eval_budget", "{r}");
}

#[test]
fn evaluation_budget_options_are_validated() {
    let ir = counter(
        json!([sum_to(10, 100, json!({"local": "n"}))]),
        10,
        json!([closed_form()]),
    );
    let m = model(&ir);
    for opts in [
        json!({"max_eval_depth": 0}),
        json!({"max_eval_depth": 4097}),
        json!({"max_eval_calls": 0}),
    ] {
        assert!(check(&m, &opts, None).is_err(), "{opts}");
    }
}

/// 素朴なフィボナッチ数。覚えた値の表がなければ、呼び出しの回数が引数に対して指数的に増える。
#[test]
fn remembered_values_keep_the_number_of_calls_small() {
    let fib = json!({
        "name": "fib",
        "params": [{"name": "n", "type": {"int": {"min": 0, "max": 30}}}],
        "returns": {"int": {"min": 0, "max": 1_000_000}},
        "decreases": {"local": "n"},
        "body": {"ite": [
            {"lt": [{"local": "n"}, {"int": 2}]},
            {"local": "n"},
            {"add": [
                call("fib", json!([{"sub": [{"local": "n"}, {"int": 1}]}])),
                call("fib", json!([{"sub": [{"local": "n"}, {"int": 2}]}]))
            ]}
        ]}
    });
    let inv = json!({"name": "fib20", "expr": {"eq": [call("fib", json!([{"add": [{"var": 0}, {"int": 20}]}])), {"int": 6765}]}});
    let ir = counter(json!([fib]), 0, json!([inv]));
    let m = model(&ir);
    // 表があれば、fib(20) の評価で本体を評価するのは、引数 0〜20 の21回だけである。
    let r = check(&m, &json!({"certificate": true, "max_eval_calls": 21}), None).unwrap();
    assert_eq!(r["status"], "verified", "{r}");
    let again = verify_certificate(&m, &r["certificate"].to_string(), &json!({"max_eval_calls": 21}), None).unwrap();
    assert_eq!(again["status"], "verified", "{again}");
    let short = check(&m, &json!({"max_eval_calls": 20}), None).unwrap();
    assert_eq!(short["status"], "inconclusive", "{short}");
    assert_eq!(short["reason"], "eval_budget", "{short}");
}

/// 不変条件が、`n + 1` の3乗通りの引数で関数を呼ぶモデル。引数がすべて違うので、覚えた値の表は効かない。
fn many_calls(n: i64) -> Value {
    let ty = json!({"int": {"min": 0, "max": n}});
    let leaf = json!({
        "name": "leaf",
        "params": [{"name": "a", "type": ty}, {"name": "b", "type": ty}, {"name": "c", "type": ty}],
        "returns": {"bool": {}},
        "decreases": {"int": 0},
        "body": {"ge": [{"add": [{"local": "a"}, {"add": [{"local": "b"}, {"local": "c"}]}]}, {"int": 0}]}
    });
    let body = call("leaf", json!([{"local": "i"}, {"local": "j"}, {"local": "k"}]));
    let body = json!({"forall": {"name": "k", "type": ty, "body": body}});
    let body = json!({"forall": {"name": "j", "type": ty, "body": body}});
    let inv = json!({"name": "all", "expr": {"forall": {"name": "i", "type": ty, "body": body}}});
    counter(json!([leaf]), 0, json!([inv]))
}

/// 呼び出しの多い1つの式の評価の途中でも、時間の上限と中断要求で打ち切る。
#[test]
fn the_time_limit_stops_a_long_evaluation() {
    let m = model(&many_calls(4000));
    let opts = json!({"max_time_ms": 100, "max_eval_calls": 1_000_000_000_000_u64});
    let started = std::time::Instant::now();
    let r = check(&m, &opts, None).unwrap();
    assert_eq!(r["status"], "inconclusive", "{r}");
    assert_eq!(r["reason"], "max_time_ms", "{r}");
    assert!(
        started.elapsed() < std::time::Duration::from_secs(10),
        "{:?}",
        started.elapsed()
    );

    let started = std::time::Instant::now();
    let interrupt = move || started.elapsed() > std::time::Duration::from_millis(100);
    let r = check(&m, &json!({"max_eval_calls": 1_000_000_000_000_u64}), Some(&interrupt)).unwrap();
    assert_eq!(r["status"], "inconclusive", "{r}");
    assert_eq!(r["reason"], "interrupted", "{r}");
    assert!(
        started.elapsed() < std::time::Duration::from_secs(10),
        "{:?}",
        started.elapsed()
    );
}

/// 証明書の検査も、1つの状態の検査の途中で時間の上限に達したら打ち切る。
#[test]
fn the_time_limit_stops_a_long_certificate_check() {
    let light = model(&many_calls(3));
    let r = check(&light, &json!({"certificate": true}), None).unwrap();
    assert_eq!(r["status"], "verified", "{r}");
    let heavy = model(&many_calls(4000));
    let opts = json!({"max_time_ms": 100, "max_eval_calls": 1_000_000_000_000_u64, "allow_other_model": true});
    let started = std::time::Instant::now();
    let again = verify_certificate(&heavy, &r["certificate"].to_string(), &opts, None).unwrap();
    assert_eq!(again["status"], "inconclusive", "{again}");
    assert_eq!(again["reason"], "max_time_ms", "{again}");
    assert!(
        started.elapsed() < std::time::Duration::from_secs(10),
        "{:?}",
        started.elapsed()
    );
}

/// 入れ子の深さの上限いっぱいの再帰も、評価のスレッドのスタックで足りる。
#[test]
fn recursion_up_to_the_maximum_depth_fits_on_the_stack() {
    let deep = json!({"name": "deep", "expr": {"ge": [call("sum_to", json!([{"int": 4000}])), {"int": 0}]}});
    let ir = counter(
        json!([sum_to(4000, 8_002_000, json!({"local": "n"}))]),
        1,
        json!([deep]),
    );
    let r = check(&model(&ir), &json!({"max_eval_depth": 4096}), None).unwrap();
    assert_eq!(r["status"], "verified", "{r}");
}

/// 覚えた値の表が上限に達して空にしても、結果は変わらない。
/// 約53万回の違う呼び出し（重みはそれぞれ8）は、重みの和が表の上限（2^21）を2度超える。
#[test]
fn clearing_the_full_table_keeps_the_result() {
    let ir = many_calls(80);
    let r = check(&model(&ir), &json!({"certificate": true}), None).unwrap();
    assert_eq!(r["status"], "verified", "{r}");
    recheck(&ir, &r);
}
