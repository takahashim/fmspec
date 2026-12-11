//! IRの読み込み。未知のバージョン・演算子、未定義参照、型不整合、重複定義を拒否する（仕様書 §6）。

#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use fmspec_core::kernel::eval::{ErrKind, EvalState};
use fmspec_core::kernel::evidence::{Certificate, Claim, TraceStep};
use fmspec_core::kernel::step::{Enumerated, Site};
use fmspec_core::kernel::typing::InvalidModel;
use fmspec_ir::{
    args_to_json, certificate_from_json, certificate_to_json, default_conditions, load, output_to_json,
    read_certificate, read_trace, state_to_json, trace_from_json, trace_to_json, value_from_json, LoadError, Trace,
    TraceError,
};
use serde_json::{json, Value};

fn base() -> Value {
    json!({
        "ir_version": 1,
        "name": "m",
        "enums": [{"name": "color", "variants": ["red", "green"]}],
        "states": [
            {"id": 0, "name": "n", "type": {"int": {"min": 0, "max": 3}}, "initial": {"int": 0}},
            {"id": 1, "name": "on", "type": {"bool": {}}, "initial": {"bool": false}},
            {"id": 2, "name": "c", "type": {"enum": "color"}, "initial": {"enum": {"type": "color", "variant": "green"}}}
        ],
        "actions": [{
            "name": "inc",
            "params": [{"name": "d", "type": {"int": {"min": 1, "max": 2}}}],
            "choices": [{"name": "flip", "type": {"bool": {}}}],
            "guard": {"lt": [{"var": 0}, {"int": 3}]},
            "updates": [
                {"target": 0, "expr": {"add": [{"var": 0}, {"param": 0}]}},
                {"target": 1, "expr": {"choice": 0}}
            ],
            "output": {"type": {"enum": "color"}, "expr": {"var": 2}}
        }],
        "invariants": [{"name": "bounded", "expr": {"le": [{"var": 0}, {"int": 3}]}}],
        "contracts": [{"name": "grows", "action": "inc", "expr": {"gt": [{"next": 0}, {"var": 0}]}}],
        "terminal": {"eq": [{"var": 0}, {"int": 3}]}
    })
}

fn with(change: impl FnOnce(&mut Value)) -> Result<fmspec_ir::Model, LoadError> {
    let mut ir = base();
    change(&mut ir);
    load(&ir.to_string())
}

fn schema_error(change: impl FnOnce(&mut Value)) -> String {
    match with(change) {
        Err(LoadError::Schema { path, message }) => format!("{path}: {message}"),
        Err(other) => panic!("should be rejected as a format error: {other:?}"),
        Ok(_) => panic!("accepted an IR that should be rejected"),
    }
}

fn invalid(change: impl FnOnce(&mut Value)) -> InvalidModel {
    match with(change) {
        Err(LoadError::Invalid { reason, .. }) => reason,
        Err(other) => panic!("should be rejected by IR validation: {other:?}"),
        Ok(_) => panic!("accepted an IR that should be rejected"),
    }
}

#[test]
fn the_base_model_loads() {
    let m = with(|_| {}).unwrap_or_else(|e| panic!("{e}"));
    assert_eq!(m.names.states, vec!["n", "on", "c"]);
    assert_eq!(m.raw().inits, vec![vec![0, 0, 1]]);
    assert_eq!(m.raw().actions[0].n_params, 1);
    assert_eq!(m.raw().actions[0].domains.len(), 2);
}

#[test]
fn unknown_versions_operators_and_keys_are_rejected() {
    assert!(schema_error(|ir| ir["ir_version"] = json!(2)).contains("unsupported IR version"));
    assert!(schema_error(|ir| ir["ir_version"] = json!("1")).contains("unsupported IR version"));
    assert!(
        schema_error(|ir| ir["invariants"][0]["expr"] = json!({"xor": [{"bool": true}, {"bool": true}]}))
            .contains("unknown operator")
    );
    assert!(schema_error(|ir| ir["extra"] = json!(1)).contains("unknown key"));
    assert!(schema_error(|ir| ir["actions"][0]["gaurd"] = json!({"bool": true})).contains("unknown key"));
    assert!(schema_error(|ir| ir["invariants"][0]["expr"] = json!({"le": [{"var": 0}]})).contains("operands"));
    assert!(schema_error(|ir| ir["invariants"][0]["expr"] = json!({"int": 1.5})).contains("integer"));
    assert!(
        schema_error(|ir| ir["invariants"][0]["expr"] = json!({"int": 9223372036854775808u64})).contains("integer")
    );
    assert!(schema_error(|ir| ir["invariants"][0]["expr"] = json!({"var": -1})).contains("index"));
    assert!(schema_error(|ir| ir["invariants"][0]["expr"] = json!({"bool": true, "int": 1})).contains("exactly one"));
    assert!(matches!(load("{"), Err(LoadError::Json(_))));
    // List の長さの上限。2^32 + 1 は、32ビットで切り詰めると 1 になるが、そう読まない。
    for max in [json!(1025), json!(4_294_967_297u64), json!(-1)] {
        let list = json!({"list": {"of": {"bool": {}}, "max": max}});
        assert!(schema_error(|ir| ir["states"][1]["type"] = list).contains("from 0 to 1024"));
    }
}

#[test]
fn undefined_names_are_rejected() {
    assert!(schema_error(|ir| ir["states"][2]["type"] = json!({"enum": "shape"})).contains("undefined enum"));
    assert!(schema_error(|ir| ir["contracts"][0]["action"] = json!("dec")).contains("undefined action"));
    let bad_label = json!({"eq": [{"var": 2}, {"enum": {"type": "color", "variant": "blue"}}]});
    assert!(schema_error(|ir| ir["invariants"][0]["expr"] = bad_label).contains("undefined label"));
}

#[test]
fn duplicate_definitions_are_rejected() {
    assert!(schema_error(|ir| ir["states"][1]["name"] = json!("n")).contains("more than once"));
    assert!(schema_error(|ir| ir["enums"][0]["variants"] = json!(["red", "red"])).contains("more than once"));
    assert!(schema_error(|ir| ir["actions"][0]["choices"][0]["name"] = json!("d")).contains("more than once"));
    assert!(schema_error(|ir| {
        let copy = ir["invariants"][0].clone();
        ir["invariants"].as_array_mut().unwrap().push(copy);
    })
    .contains("more than once"));
    assert!(schema_error(|ir| {
        let copy = ir["actions"][0].clone();
        ir["actions"].as_array_mut().unwrap().push(copy);
    })
    .contains("more than once"));
    assert!(schema_error(|ir| ir["states"][1]["id"] = json!(2)).contains("definition index"));
}

#[test]
fn type_errors_are_rejected() {
    assert!(schema_error(|ir| ir["states"][1]["initial"] = json!({"int": 0})).contains("type of the initial value"));
    let constant = json!([{"name": "k", "type": {"int": {"min": 0, "max": 3}}, "value": {"bool": true}}]);
    assert!(schema_error(|ir| ir["constants"] = constant).contains("type of the value of a constant"));
    // 範囲外の初期値は、初期状態を作る前に見つかるので、初期状態の添字（InvalidModel::Initial）でなく、
    // 初期値の位置を示す形式の誤りとする。
    assert_eq!(
        schema_error(|ir| ir["states"][0]["initial"] = json!({"int": 4})),
        "$.states[0].initial: the initial value 4 of state variable \"n\" is outside its type"
    );
    assert_eq!(
        invalid(|ir| ir["states"][0]["type"] = json!({"int": {"min": 1, "max": 0}})),
        InvalidModel::StateType(0)
    );
    let empty = json!({"name": "empty", "variants": []});
    assert_eq!(
        invalid(|ir| ir["enums"].as_array_mut().unwrap().push(empty)),
        InvalidModel::EmptyEnum(1)
    );
    assert_eq!(
        invalid(|ir| ir["actions"][0]["guard"] = json!({"var": 0})),
        InvalidModel::Guard(0)
    );
    assert_eq!(
        invalid(|ir| ir["actions"][0]["guard"] = json!({"lt": [{"var": 5}, {"int": 3}]})),
        InvalidModel::Guard(0)
    );
    assert_eq!(
        invalid(|ir| ir["actions"][0]["guard"] = json!({"lt": [{"param": 1}, {"int": 3}]})),
        InvalidModel::Guard(0)
    );
    assert_eq!(
        invalid(|ir| ir["actions"][0]["updates"][1]["expr"] = json!({"param": 0})),
        InvalidModel::Update(0, 1)
    );
    let again = json!({"target": 0, "expr": {"int": 1}});
    assert_eq!(
        invalid(|ir| ir["actions"][0]["updates"][1] = again),
        InvalidModel::DuplicateUpdate(0, 1)
    );
    assert_eq!(
        invalid(|ir| ir["actions"][0]["updates"][1]["target"] = json!(3)),
        InvalidModel::Update(0, 1)
    );
    assert_eq!(
        invalid(|ir| ir["actions"][0]["output"]["expr"] = json!({"var": 0})),
        InvalidModel::Output(0)
    );
    assert_eq!(
        invalid(|ir| ir["invariants"][0]["expr"] = json!({"eq": [{"var": 0}, {"var": 1}]})),
        InvalidModel::Invariant(0)
    );
    assert_eq!(
        invalid(|ir| ir["invariants"][0]["expr"] = json!({"eq": [{"next": 0}, {"int": 1}]})),
        InvalidModel::Invariant(0)
    );
    assert_eq!(
        invalid(|ir| ir["invariants"][0]["expr"] = json!({"all": [{"var": 0}]})),
        InvalidModel::Invariant(0)
    );
    assert_eq!(
        invalid(|ir| ir["contracts"][0]["expr"] = json!({"eq": [{"output": {}}, {"int": 1}]})),
        InvalidModel::Contract(0)
    );
    assert_eq!(invalid(|ir| ir["terminal"] = json!({"int": 1})), InvalidModel::Terminal);
    // エラーには、名前を使った説明が付く。
    let message = with(|ir| ir["actions"][0]["guard"] = json!({"var": 0}))
        .err()
        .unwrap()
        .to_string();
    assert!(message.contains("\"inc\""), "{message}");
    // ドメインの式は、それより後の引数を参照できない。
    let message = with(|ir| ir["actions"][0]["params"][0]["in"] = json!({"choice": 0}))
        .err()
        .unwrap()
        .to_string();
    assert!(
        message.contains("the domain of argument \"d\" of action \"inc\" is invalid"),
        "{message}"
    );
}

#[test]
fn the_digest_ignores_key_order_and_source_locations() {
    let m = with(|_| {}).unwrap();
    let reordered = r#"{"name": "m", "ir_version": 1, "states": []}"#;
    let plain = r#"{"ir_version": 1, "name": "m", "states": []}"#;
    assert_eq!(load(reordered).unwrap().digest, load(plain).unwrap().digest);
    let located = with(|ir| ir["invariants"][0]["source"] = json!({"file": "spec/tickets.rb", "line": 12})).unwrap();
    assert_eq!(located.digest, m.digest);
    assert_eq!(located.names.invariant_sources[0].as_ref().unwrap().line, 12);
    let changed = with(|ir| ir["invariants"][0]["expr"] = json!({"le": [{"var": 0}, {"int": 2}]})).unwrap();
    assert_ne!(changed.digest, m.digest);
    assert!(m.digest.starts_with("sha256:") && m.digest.len() == 7 + 64);
}

#[test]
fn traces_round_trip_through_json() {
    let m = with(|_| {}).unwrap();
    let steps = vec![TraceStep {
        action: 0,
        args: vec![2, 1],
        output: Some(1),
        state: vec![2, 1, 1],
    }];
    for claim in [
        Claim::Invariant(0),
        Claim::Contract(0),
        Claim::Deadlock,
        Claim::InvariantError(0, ErrKind::Overflow),
        Claim::ContractError(0, ErrKind::TypeMismatch),
        Claim::TerminalError(ErrKind::Unbound),
        Claim::StepError(0, vec![2, 0], Site::Guard, ErrKind::Overflow),
        Claim::StepError(0, vec![2, 0], Site::Update(1), ErrKind::OutOfRange(4)),
        Claim::StepError(0, vec![1, 1], Site::Output, ErrKind::OutOfRange(-1)),
    ] {
        let trace = Trace {
            conditions: default_conditions(&m, true),
            start: vec![0, 0, 1],
            steps: steps.clone(),
            claim,
            seed: Some(42),
        };
        let json = trace_to_json(&m, &trace);
        let back = trace_from_json(&m, &json.to_string()).unwrap_or_else(|e| panic!("{e}\n{json}"));
        assert_eq!(
            (back.start, back.steps, back.claim, back.seed),
            (trace.start, trace.steps, trace.claim, trace.seed)
        );
        assert_eq!(back.conditions, trace.conditions);
    }
    let trace = Trace {
        conditions: default_conditions(&m, false),
        start: vec![0, 0, 1],
        steps,
        claim: Claim::Deadlock,
        seed: None,
    };
    let json = trace_to_json(&m, &trace);
    assert_eq!(json["initial"], json!({"n": 0, "on": false, "c": "green"}));
    assert_eq!(json["steps"][0]["args"], json!({"d": 2}));
    assert_eq!(json["steps"][0]["choices"], json!({"flip": true}));
    assert_eq!(json["steps"][0]["output"], json!({"value": "green"}));
    assert_eq!(json["steps"][0]["state"], json!({"n": 2, "on": true, "c": "green"}));
}

#[test]
fn evidence_for_another_model_is_refused() {
    let m = with(|_| {}).unwrap();
    let other = with(|ir| ir["states"][0]["initial"] = json!({"int": 1})).unwrap();
    let cert = Certificate {
        conditions: default_conditions(&m, false),
        states: vec![vec![3, 1, 0], vec![0, 0, 1]],
    };
    let json = certificate_to_json(&m, &cert).to_string();
    // 読み込みで、状態を符号化列の辞書順に整列する。
    assert_eq!(
        certificate_from_json(&m, &json).unwrap().states,
        vec![vec![0, 0, 1], vec![3, 1, 0]]
    );
    assert!(matches!(
        certificate_from_json(&other, &json),
        Err(TraceError::DigestMismatch { .. })
    ));
    let trace = Trace {
        conditions: default_conditions(&m, false),
        start: vec![0, 0, 1],
        steps: vec![],
        claim: Claim::Deadlock,
        seed: None,
    };
    let json = trace_to_json(&m, &trace).to_string();
    assert!(matches!(
        trace_from_json(&other, &json),
        Err(TraceError::DigestMismatch { .. })
    ));
    assert!(matches!(
        read_trace(&other, &json, false),
        Err(TraceError::DigestMismatch { .. })
    ));
    assert!(matches!(trace_from_json(&m, "[]"), Err(TraceError::Format(_))));
    // 指定すれば、別のモデルに対する証拠も、このモデルの名前と型で読み、証拠の digest を返す。
    let loaded = read_trace(&other, &json, true).unwrap();
    assert_eq!(loaded.evidence.start, vec![0, 0, 1]);
    assert_eq!(loaded.other_model_digest.as_deref(), Some(m.digest.as_str()));
    assert_eq!(read_trace(&m, &json, true).unwrap().other_model_digest, None);
    let cert_json = certificate_to_json(&m, &cert).to_string();
    let loaded = read_certificate(&other, &cert_json, true).unwrap();
    assert_eq!(loaded.evidence.states, vec![vec![0, 0, 1], vec![3, 1, 0]]);
    assert_eq!(loaded.other_model_digest.as_deref(), Some(m.digest.as_str()));
    // 読めなければ、別のモデルに対する証拠であることを添える。
    let mut broken: Value = serde_json::from_str(&json).unwrap();
    broken["steps"] = json!(1);
    match read_trace(&other, &broken.to_string(), true) {
        Err(TraceError::OtherModel { found, error }) => {
            assert_eq!(found, m.digest);
            assert!(matches!(*error, TraceError::Format(_)));
        }
        r => panic!("{r:?}"),
    }
    // 同じモデルなら、添えない。
    assert!(matches!(
        read_trace(&m, &broken.to_string(), true),
        Err(TraceError::Format(_))
    ));
}

#[test]
fn initial_states_are_the_filtered_product_of_candidates() {
    let set_initial = |ir: &mut Value, i: usize, candidates: Value| {
        let state = ir["states"][i].as_object_mut().unwrap();
        state.remove("initial");
        state.insert("initial_in".to_string(), candidates);
    };
    let m = with(|ir| {
        set_initial(ir, 0, json!([{"int": 2}, {"int": 0}, {"int": 1}, {"int": 0}]));
        set_initial(
            ir,
            2,
            json!([{"enum": {"type": "color", "variant": "green"}}, {"enum": {"type": "color", "variant": "red"}}]),
        );
        ir["initial_constraint"] = json!({"ne": [{"var": 0}, {"int": 1}]});
    })
    .unwrap();
    // 候補の重複を除き、符号化列の辞書順に並べる。
    assert_eq!(
        m.raw().inits,
        vec![vec![0, 0, 0], vec![0, 0, 1], vec![2, 0, 0], vec![2, 0, 1]]
    );

    // 初期状態が複数あるモデルのトレースは、開始状態を initial に記録する。
    let trace = Trace {
        conditions: default_conditions(&m, false),
        start: vec![2, 0, 0],
        steps: vec![],
        claim: Claim::Deadlock,
        seed: None,
    };
    let mut json = trace_to_json(&m, &trace);
    assert_eq!(json["initial"], json!({"n": 2, "on": false, "c": "red"}));
    assert_eq!(trace_from_json(&m, &json.to_string()).unwrap().start, vec![2, 0, 0]);
    json.as_object_mut().unwrap().remove("initial");
    assert!(trace_from_json(&m, &json.to_string()).is_err());

    let m = with(|ir| ir["initial_constraint"] = Value::Null).unwrap();
    assert_eq!(m.raw().inits, vec![vec![0, 0, 1]]);
    assert!(schema_error(|ir| set_initial(ir, 0, json!([]))).contains("non-empty"));
    assert!(schema_error(|ir| ir["states"][0]["initial_in"] = json!([{"int": 0}])).contains("exactly one"));
    assert!(schema_error(|ir| ir["initial_constraint"] = json!({"int": 0})).contains("initial condition"));
    assert!(schema_error(|ir| ir["initial_constraint"] = json!({"bool": false})).contains("no initial state satisfies"));
    assert!(schema_error(|ir| ir["initial_constraint"] = json!({"param": 0})).contains("initial condition"));
    assert_eq!(
        schema_error(|ir| set_initial(ir, 0, json!([{"int": 0}, {"int": 4}]))),
        "$.states[0].initial_in[1]: the initial value 4 of state variable \"n\" is outside its type"
    );
}

#[test]
fn map_transitions_preserve_public_arguments_internal_choices_and_pre_state_output() {
    let bit = json!({"int": {"min": 0, "max": 1}});
    let key_type = json!({"enum": "key"});
    let map_type = json!({"map": {"key": key_type, "value": bit}});
    let map = json!({"var": 0});
    let param = json!({"param": 0});
    let key = json!({"unwrap": [param]});
    let old = json!({"get": [map, key]});
    let ir = json!({
        "ir_version": 1,
        "name": "map_changes",
        "enums": [{"name": "key", "variants": ["right", "left"]}],
        "states": [{"name": "items", "type": map_type,
                    "initial": {"map": {"key": key_type, "value": bit, "items": []}}}],
        "actions": [{
            "name": "change",
            "params": [{"name": "key", "type": {"option": key_type}}],
            "choices": [{"name": "remove", "type": {"bool": {}}}],
            "guard": {"all": [{"is_some": [param]}, {"has_key": [map, key]}]},
            "updates": [{"target": 0, "expr": {"ite": [
                {"choice": 0}, {"delete": [map, key]}, {"put": [map, key, {"sub": [{"int": 1}, old]}]}
            ]}}],
            "output": {"type": bit, "expr": old}
        }]
    });
    let model = load(&ir.to_string()).unwrap();
    let keys = ["right", "left"];
    let entries = [None, Some(0), Some(1)];
    let map_json = |values: [Option<i64>; 2]| {
        Value::Array(
            keys.iter()
                .zip(values)
                .filter_map(|(name, value)| value.map(|v| json!([name, v])))
                .collect(),
        )
    };

    // 全9状態について、探索の訪問順や初期状態からの到達可否に依存せずに照合する。
    for right in entries {
        for left in entries {
            let values = [right, left];
            let before = map_json(values);
            let state = value_from_json(&model.names.enums, &model.names.state_types[0], &before).unwrap();
            let Some(Enumerated::Ok(transitions)) =
                model
                    .checked()
                    .successors(0, &state, &mut EvalState::new(256, 1_000_000))
            else {
                panic!("failed to enumerate the valid transitions: {before}");
            };
            let mut actual = Vec::new();
            for transition in transitions {
                let (params, choices) = args_to_json(&model, 0, &transition.args);
                actual.push((
                    params,
                    choices,
                    output_to_json(&model, 0, transition.output),
                    state_to_json(&model, &transition.state),
                ));
            }

            let mut expected = Vec::new();
            for (i, value) in values.iter().enumerate() {
                if let Some(previous) = value {
                    for remove in [false, true] {
                        let mut after = values;
                        after[i] = if remove { None } else { Some(1 - previous) };
                        expected.push((
                            json!({"key": {"some": keys[i]}}),
                            json!({"remove": remove}),
                            json!({"value": previous}),
                            json!({"items": map_json(after)}),
                        ));
                    }
                }
            }

            assert_eq!(actual.len(), expected.len(), "before={before}: {actual:?}");
            assert!(
                expected.iter().all(|edge| actual.contains(edge)),
                "before={before}: expected={expected:?}, actual={actual:?}"
            );
        }
    }
}

#[test]
fn map_encoding_and_get_agree_on_composite_key_rows() {
    let bit = json!({"int": {"min": -1, "max": 0}});
    let key = json!({"option": {"record": [
        {"name": "n", "type": bit}, {"name": "flag", "type": {"bool": {}}}
    ]}});
    let value = json!({"int": {"min": 0, "max": 9}});
    let some = |n, flag| {
        json!({"some": [{"record": [
            {"name": "n", "expr": {"int": n}}, {"name": "flag", "expr": {"bool": flag}}
        ]}]})
    };
    let ir = json!({
        "ir_version": 1, "name": "map_read",
        "states": [{"name": "map", "type": {"map": {"key": key, "value": value}},
            "initial": {"map": {"key": key, "value": value, "items": []}}}],
        "actions": [
            {"name": "first", "output": {"type": value, "expr": {"get": [{"var": 0}, some(-1, false)]}}},
            {"name": "last", "output": {"type": value, "expr": {"get": [{"var": 0}, some(0, true)]}}},
            {"name": "missing", "output": {"type": value, "expr": {"get": [{"var": 0}, {"none": key["option"]}]}}}
        ]
    });
    let model = load(&ir.to_string()).unwrap();
    let ty = &model.names.state_types[0];
    let last = json!({"some": {"n": 0, "flag": true}});
    let first = json!({"some": {"n": -1, "flag": false}});
    let entries = json!([[last, 9], [first, 4]]);
    let slots = value_from_json(&model.names.enums, ty, &entries).unwrap();
    // None, Some(-1,false), Some(-1,true), Some(0,false), Some(0,true).
    assert_eq!(slots, vec![0, 0, 1, 4, 0, 0, 0, 0, 1, 9]);
    for (action, expected) in [(0, 4), (1, 9)] {
        let Some(Enumerated::Ok(transitions)) =
            model
                .checked()
                .successors(action, &slots, &mut EvalState::new(256, 1_000_000))
        else {
            panic!("cannot read an existing key of the Map");
        };
        assert_eq!(transitions.len(), 1);
        assert_eq!(transitions[0].output, Some(expected));
    }
    assert!(matches!(
        model
            .checked()
            .successors(2, &slots, &mut EvalState::new(256, 1_000_000)),
        Some(Enumerated::Fail(
            _,
            Site::Output,
            ErrKind::Failed(fmspec_core::slot::map_lookup::MISSING_KEY)
        ))
    ));
}
