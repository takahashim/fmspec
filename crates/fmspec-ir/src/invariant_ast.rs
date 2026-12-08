//! 式ブロックを持つ宣言の記録と、IRの対応の検査（中核の検証済みの `ast_check::check_declarations`）を呼ぶ。
//!
//! 記録とIRのJSONは、`ir_json::to_json` で中核の木に機械的に写す。対応の判断は中核が行う。

use crate::ir_json::to_json;
use fmspec_core::ir::ast_check::{check_declarations, AstCheck};
use serde_json::Value;

/// 宣言の記録ごとの検査の結果。
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum AstStatus {
    /// 対応を確かめた。
    Verified,
    /// 対応を定めていない構文を含むので、確かめていない。
    Unsupported,
    /// 対応しない（変換器の誤り）。
    Mismatch,
}

impl AstStatus {
    pub fn as_str(self) -> &'static str {
        match self {
            AstStatus::Verified => "verified",
            AstStatus::Unsupported => "unsupported",
            AstStatus::Mismatch => "mismatch",
        }
    }
}

/// 宣言の記録の列 `{"declarations": [{"kind", "name", "block"}, ...]}` の各記録が、IRの同じ名前の宣言に
/// 対応するかを確かめる。結果は記録の順に並ぶ。記録の列かIRの不変条件の列が読めなければ `None`。
pub fn check_invariant_ast(records: &Value, ir: &Value) -> Option<Vec<AstStatus>> {
    let results = check_declarations(&to_json(records), &to_json(ir))?;
    Some(
        results
            .into_iter()
            .map(|r| match r {
                AstCheck::Verified => AstStatus::Verified,
                AstCheck::Unsupported => AstStatus::Unsupported,
                AstCheck::Mismatch => AstStatus::Mismatch,
            })
            .collect(),
    )
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::json;

    fn call(receiver: Value, name: &str, arguments: Vec<Value>) -> Value {
        json!({"call": {"receiver": receiver, "name": name, "arguments": arguments, "block": null,
                        "safe_navigation": false}})
    }

    fn state(name: &str) -> Value {
        call(json!({"local": "s"}), name, vec![])
    }

    fn block(body: Value) -> Value {
        json!({"block": {"parameters": ["s"], "body": [body]}})
    }

    fn ir(expr: Value) -> Value {
        json!({
            "states": [{"name": "n"}, {"name": "on"}],
            "constants": [{"name": "limit"}],
            "invariants": [{"name": "i", "expr": expr}]
        })
    }

    fn status(body: Value, expr: Value) -> Option<AstStatus> {
        let records = json!({"declarations": [{"kind": "invariant", "name": "i", "block": block(body)}]});
        check_invariant_ast(&records, &ir(expr))?.first().copied()
    }

    // s.n + 1 <= const(:limit) && !s.on
    fn body() -> Value {
        let sum = call(state("n"), "+", vec![json!({"integer": 1})]);
        let limit = call(Value::Null, "const", vec![json!({"symbol": "limit"})]);
        let le = call(sum, "<=", vec![limit]);
        let not = call(json!({"parentheses": [state("on")]}), "!", vec![]);
        json!({"and": [le, not]})
    }

    fn expr() -> Value {
        json!({"all": [
            {"le": [{"add": [{"var": 0}, {"int": 1}]}, {"const": "limit"}]},
            {"not": [{"var": 1}]}
        ]})
    }

    #[test]
    fn verifies_the_matching_ir() {
        assert_eq!(status(body(), expr()), Some(AstStatus::Verified));
    }

    #[test]
    fn rejects_a_wrong_state_operator_literal_or_constant() {
        let tampered = [
            json!({"all": [{"le": [{"add": [{"var": 1}, {"int": 1}]}, {"const": "limit"}]}, {"not": [{"var": 1}]}]}),
            json!({"all": [{"lt": [{"add": [{"var": 0}, {"int": 1}]}, {"const": "limit"}]}, {"not": [{"var": 1}]}]}),
            json!({"all": [{"le": [{"add": [{"var": 0}, {"int": 2}]}, {"const": "limit"}]}, {"not": [{"var": 1}]}]}),
            json!({"all": [{"le": [{"add": [{"var": 0}, {"int": 1}]}, {"int": 3}]}, {"not": [{"var": 1}]}]}),
            json!({"any": [{"le": [{"add": [{"var": 0}, {"int": 1}]}, {"const": "limit"}]}, {"not": [{"var": 1}]}]}),
            json!({"all": [{"not": [{"var": 1}]}, {"le": [{"add": [{"var": 0}, {"int": 1}]}, {"const": "limit"}]}]}),
            json!({"all": [{"le": [{"int": 1}, {"add": [{"var": 0}, {"const": "limit"}]}]}, {"not": [{"var": 1}]}]}),
        ];
        for e in tampered {
            assert_eq!(status(body(), e.clone()), Some(AstStatus::Mismatch), "{e}");
        }
    }

    #[test]
    fn reports_syntax_outside_the_relation_as_unsupported() {
        // 演算子とIRのキーが合っていれば、対応を定めていない構文（量化の束縛変数）のところで「確かめていない」になる。
        let bound = call(state("n"), "==", vec![json!({"local": "x"})]);
        let eq_local = json!({"eq": [{"var": 0}, {"local": "x"}]});
        assert_eq!(status(bound.clone(), eq_local), Some(AstStatus::Unsupported));
        // 演算子とIRのキーが合わなければ、オペランドを見る前に「対応しない」になる。
        assert_eq!(status(bound, json!({"bool": true})), Some(AstStatus::Mismatch));
        let safe = json!({"call": {"receiver": {"local": "s"}, "name": "n", "arguments": [], "block": null,
                                   "safe_navigation": true}});
        assert_eq!(status(safe, json!({"var": 0})), Some(AstStatus::Unsupported));
    }

    fn label(l: &str) -> Value {
        json!({"symbol": l})
    }

    fn enum_lit(t: &str, v: &str) -> Value {
        json!({"enum": {"type": t, "variant": v}})
    }

    #[test]
    fn labels_take_any_enum_type_but_the_same_variant() {
        let body = call(state("n"), "==", vec![label("red")]);
        let eq = |v: Value| json!({"eq": [{"var": 0}, v]});
        assert_eq!(
            status(body.clone(), eq(enum_lit("color", "red"))),
            Some(AstStatus::Verified)
        );
        // 列挙型は制約しない。型の合わない選び方は中核の型付けが拒否する。
        assert_eq!(
            status(body.clone(), eq(enum_lit("shade", "red"))),
            Some(AstStatus::Verified)
        );
        assert_eq!(
            status(body.clone(), eq(enum_lit("color", "green"))),
            Some(AstStatus::Mismatch)
        );
        assert_eq!(status(body, eq(json!({"int": 0}))), Some(AstStatus::Mismatch));
    }

    #[test]
    fn indexing_matches_one_of_the_four_forms() {
        let at = |a: Value| call(state("n"), "[]", vec![a]);
        let of = json!({"var": 0});
        let cases = [
            (
                at(label("red")),
                json!({"get": [of, enum_lit("color", "red")]}),
                AstStatus::Verified,
            ),
            (
                at(json!({"integer": 0})),
                json!({"at": [of, {"int": 0}]}),
                AstStatus::Verified,
            ),
            (
                at(label("x")),
                json!({"field": {"of": of, "name": "x"}}),
                AstStatus::Verified,
            ),
            (
                at(json!({"integer": 1})),
                json!({"nth": {"of": of, "index": 1}}),
                AstStatus::Verified,
            ),
            (
                at(label("x")),
                json!({"field": {"of": of, "name": "y"}}),
                AstStatus::Mismatch,
            ),
            (
                at(json!({"integer": 1})),
                json!({"nth": {"of": of, "index": 0}}),
                AstStatus::Mismatch,
            ),
            (
                at(json!({"integer": 1})),
                json!({"field": {"of": of, "name": "x"}}),
                AstStatus::Mismatch,
            ),
            (
                at(json!({"integer": 0})),
                json!({"at": [{"var": 1}, {"int": 0}]}),
                AstStatus::Mismatch,
            ),
        ];
        for (body, e, want) in cases {
            assert_eq!(status(body, e.clone()), Some(want), "{e}");
        }
    }

    #[test]
    fn functions_and_predicates_keep_their_operands_in_order() {
        let f = |name: &str, args: Vec<Value>| call(Value::Null, name, args);
        let ite = f("ite", vec![state("on"), state("n"), json!({"integer": 2})]);
        let ok = json!({"ite": [{"var": 1}, {"var": 0}, {"int": 2}]});
        let swapped = json!({"ite": [{"var": 1}, {"int": 2}, {"var": 0}]});
        assert_eq!(status(ite.clone(), ok), Some(AstStatus::Verified));
        assert_eq!(status(ite, swapped), Some(AstStatus::Mismatch));
        let implies = f("implies", vec![state("on"), json!({"false": {}})]);
        assert_eq!(
            status(implies.clone(), json!({"implies": [{"var": 1}, {"bool": false}]})),
            Some(AstStatus::Verified)
        );
        assert_eq!(
            status(implies, json!({"implies": [{"bool": false}, {"var": 1}]})),
            Some(AstStatus::Mismatch)
        );
        let some = call(state("n"), "some?", vec![]);
        assert_eq!(
            status(some.clone(), json!({"is_some": [{"var": 0}]})),
            Some(AstStatus::Verified)
        );
        assert_eq!(
            status(some, json!({"is_none": [{"var": 0}]})),
            Some(AstStatus::Mismatch)
        );
        let tuple = call(state("n"), "==", vec![json!({"array": [{"integer": 1}, label("red")]})]);
        let t = |a: Value, b: Value| json!({"eq": [{"var": 0}, {"tuple": [a, b]}]});
        assert_eq!(
            status(tuple.clone(), t(json!({"int": 1}), enum_lit("c", "red"))),
            Some(AstStatus::Verified)
        );
        assert_eq!(
            status(tuple, t(enum_lit("c", "red"), json!({"int": 1}))),
            Some(AstStatus::Mismatch)
        );
    }

    // プロセス w のインスタンス n 個の状態変数 `w[k].pc`（添字は k）。
    fn process_ir(n: usize, expr: Value) -> Value {
        let states: Vec<Value> = (0..n).map(|k| json!({"name": format!("w[{k}].pc")})).collect();
        json!({"states": states, "invariants": [{"name": "i", "expr": expr}]})
    }

    fn process_records(count: i64, body: Value) -> Value {
        json!({
            "declarations": [{"kind": "invariant", "name": "i", "block": block(body)}],
            "instances": [{"name": "w", "count": count}]
        })
    }

    fn done(k: usize) -> Value {
        json!({"eq": [{"var": k}, enum_lit("w.pc", "done")]})
    }

    // `s.w.count { |v| v.done } <= 1`
    fn count_body() -> Value {
        let iteration = json!({"call": {"receiver": state("w"), "name": "count", "arguments": [],
            "block": {"block": {"parameters": ["v"], "body": [call(json!({"local": "v"}), "done", vec![])]}},
            "safe_navigation": false}});
        call(iteration, "<=", vec![json!({"integer": 1})])
    }

    fn count_expr(n: usize) -> Value {
        let term = |k: usize| json!({"ite": [done(k), {"int": 1}, {"int": 0}]});
        let sum = (1..n).fold(term(0), |acc, k| json!({"add": [acc, term(k)]}));
        json!({"le": [sum, {"int": 1}]})
    }

    #[test]
    fn iterations_expand_to_the_instance_count_in_the_records() {
        for n in [1, 2, 12] {
            let records = process_records(n as i64, count_body());
            assert_eq!(
                check_invariant_ast(&records, &process_ir(n, count_expr(n))),
                Some(vec![AstStatus::Verified]),
                "{n}"
            );
        }
        // 展開の数が記録の数と違えば対応しない。
        let records = process_records(3, count_body());
        let mut ir = process_ir(3, count_expr(2));
        assert_eq!(check_invariant_ast(&records, &ir), Some(vec![AstStatus::Mismatch]));
        ir["invariants"][0]["expr"] = count_expr(3);
        assert_eq!(check_invariant_ast(&records, &ir), Some(vec![AstStatus::Verified]));
    }

    #[test]
    fn an_instance_count_that_disagrees_with_the_ir_is_rejected() {
        let ir = process_ir(3, count_expr(3));
        for count in [0, 2, 4] {
            assert_eq!(
                check_invariant_ast(&process_records(count, count_body()), &ir),
                None,
                "{count}"
            );
        }
    }

    // `forall(:c) { |x| forall(:c) { |y| x == y } }`
    fn nested_quantifier() -> Value {
        let quant = |x: &str, body: Value| {
            json!({"call": {"receiver": null, "name": "forall", "arguments": [label("c")],
                "block": {"block": {"parameters": [x], "body": [body]}}, "safe_navigation": false}})
        };
        let eq = call(json!({"local": "x"}), "==", vec![json!({"local": "y"})]);
        quant("x", quant("y", eq))
    }

    fn nested_ir(outer: &str, inner: &str, left: &str, right: &str) -> Value {
        let quant = |n: &str, body: Value| json!({"forall": {"name": n, "type": {"enum": "c"}, "body": body}});
        quant(outer, quant(inner, json!({"eq": [{"local": left}, {"local": right}]})))
    }

    #[test]
    fn quantifiers_bind_ir_locals_without_capture() {
        let body = nested_quantifier();
        assert_eq!(
            status(body.clone(), nested_ir("_1", "_2", "_1", "_2")),
            Some(AstStatus::Verified)
        );
        assert_eq!(
            status(body.clone(), nested_ir("_1", "_2", "_2", "_1")),
            Some(AstStatus::Mismatch)
        );
        // 内側が外側と同じIRの名前で束縛すると、x の参照が内側の変数を指してしまうので、対応しない。
        assert_eq!(
            status(body, nested_ir("_1", "_1", "_1", "_1")),
            Some(AstStatus::Unsupported)
        );
    }

    #[test]
    fn a_declaration_missing_from_the_ir_is_a_mismatch() {
        let records = json!({"declarations": [{"kind": "invariant", "name": "other", "block": block(body())}]});
        assert_eq!(
            check_invariant_ast(&records, &ir(expr())),
            Some(vec![AstStatus::Mismatch])
        );
    }
}
