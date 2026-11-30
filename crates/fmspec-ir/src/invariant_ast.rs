//! `invariant_ast` の宣言の記録と、IRの対応の検査（中核の検証済みの `ast_check::check_declarations`）を呼ぶ。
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

    // s.n + 1 <= s.limit && !s.on
    fn body() -> Value {
        let sum = call(state("n"), "+", vec![json!({"integer": 1})]);
        let le = call(sum, "<=", vec![state("limit")]);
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
        // 演算子とIRのキーが合っていれば、ラベルのところで「確かめていない」になる。
        let label = call(state("n"), "==", vec![json!({"symbol": "red"})]);
        let enum_eq = json!({"eq": [{"var": 0}, {"enum": {"type": "color", "variant": "red"}}]});
        assert_eq!(status(label.clone(), enum_eq), Some(AstStatus::Unsupported));
        // 演算子とIRのキーが合わなければ、オペランドを見る前に「対応しない」になる。
        assert_eq!(status(label, json!({"bool": true})), Some(AstStatus::Mismatch));
        let safe = json!({"call": {"receiver": {"local": "s"}, "name": "n", "arguments": [], "block": null,
                                   "safe_navigation": true}});
        assert_eq!(status(safe, json!({"var": 0})), Some(AstStatus::Unsupported));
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
