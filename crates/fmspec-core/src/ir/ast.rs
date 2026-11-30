//! `invariant_ast` の構文木とIRのJSONの対応（仕様）。
//!
//! Ruby側の変換器（`lib/fmspec/invariant_ast.rb`）は、Prismの構文木から不変条件のIRを作る。
//! ここでは、Prismの構文木を機械的に写したJSON（射影）と、変換器が出したIRの式のJSONの対応 [`ast_rel`] を、
//! 構文ごとに、IRのどの式になるかを直接書いて定める（`docs/plans/invariant_ast.md` の「受理する構文と型」）。
//! 対応を確かめる検査は [`crate::ir::ast_check`] にある。
//!
//! IRのJSONと名前を解決したモデルの対応は [`crate::ir::ir::ir_rel`] が定める。2つを重ねると、
//! 構文木から、検査するモデルの式までの対応になる。
//!
//! 射影の形（`lib/fmspec/invariant_ast.rb` の `Projection`）：
//!
//! - `{"block": {"parameters": [名前, ...], "body": [文, ...]}}`：ブロック
//! - `{"integer": 整数}`、`{"true": {}}`、`{"false": {}}`
//! - `{"local": 名前}`：ローカル変数の参照（ブロックの引数を含む）
//! - `{"parentheses": [文, ...]}`：括弧
//! - `{"and": [左, 右]}`、`{"or": [左, 右]}`：`&&` と `||`
//! - `{"call": {"receiver", "name", "arguments": [...], "block", "safe_navigation"}}`：メソッド呼び出し。
//!   演算子（`a + b`、`!a`、`a == b`）も、受け手と引数を持つ呼び出しである。`receiver` と `block` は無ければ `null`。
//!
//! この段階で対応を定める構文は、整数と真偽値のリテラル、状態変数と定数の参照、括弧、`&&`、`||`、`!`、
//! 整数の演算、比較である。それ以外の構文には対応を定めない（[`ast_rel`] は偽）。検査は、それらを
//! 「対応を確かめられない」と報告し、対応したとは言わない。
//!
//! 型の環境は持たない。この段階の構文は、どれもオペランドの型によらず1つのIRの式になる。
//! 型の合わないIRは、中核の型付け（[`crate::value::infer::ir_type_of`]）が拒否する。

#[cfg(verus_keep_ghost)]
use crate::ir::ir::{lemma_arr_dec, lemma_get_dec, lemma_one_dec};
#[cfg(verus_keep_ghost)]
use crate::ir::ir_json::Json;
#[cfg(verus_keep_ghost)]
use crate::ir::ir_json::{absent, arr, at, get, index_of, nat_of, one, opt_arr, str_of};
use vstd::prelude::*;

verus! {

/// 式を読む文脈。ブロックの引数の名前（状態を指す）と、IRの状態変数と定数の名前の列。
pub struct AstCtx {
    pub param: Seq<char>,
    pub states: Seq<Seq<char>>,
    pub consts: Seq<Seq<char>>,
}

/// 2項の演算子のメソッド名と、IRのキー（`docs/dsl.md` の「AST から作る不変条件」の表）。
pub open spec fn binary_key(name: Seq<char>) -> Option<Seq<char>> {
    if name == "+"@ {
        Some("add"@)
    } else if name == "-"@ {
        Some("sub"@)
    } else if name == "*"@ {
        Some("mul"@)
    } else if name == "/"@ {
        Some("div"@)
    } else if name == "%"@ {
        Some("mod"@)
    } else if name == "<"@ {
        Some("lt"@)
    } else if name == "<="@ {
        Some("le"@)
    } else if name == ">"@ {
        Some("gt"@)
    } else if name == ">="@ {
        Some("ge"@)
    } else if name == "=="@ {
        Some("eq"@)
    } else if name == "!="@ {
        Some("ne"@)
    } else {
        None
    }
}

/// IRの式 `e` が、キー `k` とオペランドの配列 `xs` からなる。
pub open spec fn ir_op(e: Json, k: Seq<char>) -> Option<Seq<Json>> {
    match one(e) {
        Some((key, b)) => if key == k {
            arr(b)
        } else {
            None
        },
        None => None,
    }
}

/// 構文木の式 `a` は、文脈 `cx` のもとで、IRの式 `e` を表す。
pub open spec fn ast_rel(a: Json, e: Json, cx: AstCtx) -> bool
    decreases a, 3nat,
    via ast_rel_dec
{
    match one(a) {
        Some((k, b)) => node_rel(k, b, e, cx),
        None => false,
    }
}

/// 構文木の節点（種類 `k`、中身 `b`）は、IRの式 `e` を表す。
pub open spec fn node_rel(k: Seq<char>, b: Json, e: Json, cx: AstCtx) -> bool
    decreases b, 2nat,
    via node_rel_dec
{
    if k == "integer"@ {
        // 整数リテラル n は {"int": n}
        b matches Json::Int(n) && (one(e) matches Some((key, x)) && key == "int"@ && x == Json::Int(n))
    } else if k == "true"@ {
        // true は {"bool": true}
        one(e) == Some(("bool"@, Json::Bool(true)))
    } else if k == "false"@ {
        one(e) == Some(("bool"@, Json::Bool(false)))
    } else if k == "parentheses"@ {
        // (式) は、その式
        arr(b) matches Some(xs) && xs.len() == 1 && ast_rel(xs[0], e, cx)
    } else if k == "and"@ {
        // a && b は {"all": [a, b]}
        pair_rel(b, ir_op(e, "all"@), cx)
    } else if k == "or"@ {
        // a || b は {"any": [a, b]}
        pair_rel(b, ir_op(e, "any"@), cx)
    } else if k == "call"@ {
        call_rel(b, e, cx)
    } else {
        false
    }
}

/// 構文木の2つの式の配列 `b` が、IRのオペランドの配列 `es` を表す。
pub open spec fn pair_rel(b: Json, es: Option<Seq<Json>>, cx: AstCtx) -> bool
    decreases b, 0nat,
    via pair_rel_dec
{
    arr(b) matches Some(xs) && xs.len() == 2 && (es matches Some(ys) && ys.len() == 2 && ast_rel(xs[0], ys[0], cx)
        && ast_rel(xs[1], ys[1], cx))
}

/// ブロックを持たず、安全参照（`&.`）でない呼び出し。
pub open spec fn plain_call(b: Json) -> bool {
    &&& absent(b, "block"@)
    &&& get(b, "safe_navigation"@) == Some(Json::Bool(false))
    &&& get(b, "name"@) is Some
    &&& str_of(at(b, "name"@)) is Some
    &&& get(b, "arguments"@) is Some
    &&& arr(at(b, "arguments"@)) is Some
}

pub open spec fn call_name(b: Json) -> Seq<char> {
    str_of(at(b, "name"@))->Some_0
}

pub open spec fn call_args(b: Json) -> Seq<Json> {
    arr(at(b, "arguments"@))->Some_0
}

/// 受け手がブロックの引数（状態）である。
pub open spec fn on_state(b: Json, cx: AstCtx) -> bool {
    get(b, "receiver"@) matches Some(r) && (one(r) matches Some((k, x)) && k == "local"@ && str_of(x) == Some(cx.param))
}

/// 呼び出し（中身 `b`）は、IRの式 `e` を表す。
///
/// - `s.名前`：名前が状態変数なら `{"var": 添字}`（最初に見つかった添字）、そうでなく定数なら `{"const": 名前}`
/// - `a 演算子 b`：[`binary_key`] のキーで `{キー: [a, b]}`
/// - `!a`：`{"not": [a]}`
pub open spec fn call_rel(b: Json, e: Json, cx: AstCtx) -> bool
    decreases b, 1nat,
    via call_rel_dec
{
    plain_call(b) && {
        let name = call_name(b);
        let args = call_args(b);
        if on_state(b, cx) {
            args.len() == 0 && match index_of(cx.states, name) {
                Some(i) => one(e) matches Some((k, x)) && k == "var"@ && nat_of(x) == Some(i as nat),
                None => index_of(cx.consts, name) is Some && (one(e) matches Some((k, x)) && k == "const"@ && str_of(x) == Some(name)),
            }
        } else {
            match binary_key(name) {
                Some(key) => args.len() == 1 && (ir_op(e, key) matches Some(ys) && ys.len() == 2 && receiver_rel(b, ys[0], cx)
                    && args_rel(at(b, "arguments"@), ys.drop_first(), cx)),
                None => name == "!"@ && args.len() == 0 && (ir_op(e, "not"@) matches Some(ys) && ys.len() == 1
                    && receiver_rel(b, ys[0], cx)),
            }
        }
    }
}

/// 呼び出しの受け手が、IRの式 `e` を表す。
pub open spec fn receiver_rel(b: Json, e: Json, cx: AstCtx) -> bool
    decreases b, 0nat,
    via receiver_rel_dec
{
    get(b, "receiver"@) is Some && ast_rel(at(b, "receiver"@), e, cx)
}

/// 引数の配列 `j` の各要素が、IRの式の列 `es` を表す。
pub open spec fn args_rel(j: Json, es: Seq<Json>, cx: AstCtx) -> bool
    decreases j, 0nat,
    via args_rel_dec
{
    arr(j) matches Some(xs) && xs.len() == es.len() && forall|i: int| 0 <= i < xs.len() ==> ast_rel(#[trigger] xs[i], es[i], cx)
}

#[via_fn]
proof fn ast_rel_dec(a: Json, e: Json, cx: AstCtx) {
    lemma_one_dec(a);
}

#[via_fn]
proof fn node_rel_dec(k: Seq<char>, b: Json, e: Json, cx: AstCtx) {
    lemma_arr_dec(b);
}

#[via_fn]
proof fn pair_rel_dec(b: Json, es: Option<Seq<Json>>, cx: AstCtx) {
    lemma_arr_dec(b);
}

#[via_fn]
proof fn call_rel_dec(b: Json, e: Json, cx: AstCtx) {
    lemma_get_dec(b);
}

#[via_fn]
proof fn receiver_rel_dec(b: Json, e: Json, cx: AstCtx) {
    lemma_get_dec(b);
}

#[via_fn]
proof fn args_rel_dec(j: Json, es: Seq<Json>, cx: AstCtx) {
    lemma_arr_dec(j);
}

// ---- 宣言 ----

/// オブジェクトの `name` の文字列。なければ空の列。
pub open spec fn name_of(j: Json) -> Seq<char> {
    match get(j, "name"@) {
        Some(Json::Str(s)) => s@,
        _ => Seq::empty(),
    }
}

/// IRのJSON `ir` の、定義の列 `k`（`states`、`constants`、`invariants`）の名前の列。
pub open spec fn names_in(ir: Json, k: Seq<char>) -> Seq<Seq<char>> {
    match opt_arr(ir, k) {
        Some(xs) => xs.map_values(|x: Json| name_of(x)),
        None => Seq::empty(),
    }
}

/// ブロック `{"block": {"parameters": [p], "body": [式]}}` は、IRの式 `e` を表す。引数 `p` が状態を指す。
pub open spec fn block_rel(a: Json, e: Json, states: Seq<Seq<char>>, consts: Seq<Seq<char>>) -> bool {
    one(a) matches Some((k, b)) && k == "block"@ && get(b, "parameters"@) is Some && get(b, "body"@) is Some && (arr(
        at(b, "parameters"@),
    ) matches Some(ps) && ps.len() == 1 && (str_of(ps[0]) matches Some(p) && arr(at(b, "body"@)) matches Some(xs)
        && xs.len() == 1 && ast_rel(xs[0], e, AstCtx { param: p, states, consts })))
}

/// 宣言の記録 `{"kind": "invariant", "name", "block"}` は、IR `ir` の同じ名前の不変条件（最初に見つかったもの）に対応する。
pub open spec fn decl_rel(d: Json, ir: Json) -> bool {
    &&& get(d, "kind"@) matches Some(x) && str_of(x) == Some("invariant"@)
    &&& get(d, "block"@) is Some
    &&& index_of(names_in(ir, "invariants"@), name_of(d)) matches Some(i) && (opt_arr(ir, "invariants"@) matches Some(
        is,
    ) && get(is[i], "expr"@) is Some && block_rel(
        at(d, "block"@),
        at(is[i], "expr"@),
        names_in(ir, "states"@),
        names_in(ir, "constants"@),
    ))
}

} // verus!
