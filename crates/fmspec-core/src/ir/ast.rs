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
//! - `{"symbol": 名前}`：シンボルリテラル、`{"array": [...]}`：配列リテラル
//!
//! 対応を定める構文は、整数と真偽値のリテラル、Enum のラベル、Tuple の値、状態変数と定数の参照、括弧、
//! `&&`、`||`、`!`、整数の演算、比較、`ite`、`implies`、`some`、`some?`、`none?`、`empty?`、`include?`、`[]` である。
//! それ以外の構文（量化、プロセスの状態、インスタンスをたどる書き方など）には対応を定めない（[`ast_rel`] は偽）。
//! 検査は、それらを「対応を確かめられない」と報告し、対応したとは言わない。
//!
//! 型の環境は持たない。型によってIRの式が変わる構文（ラベルの列挙型、`[]` が Map、List、Record、Tuple の
//! どれの取り出しか）は、候補のどれかに対応すればよいと定める。型の合わない選び方をしたIRは、
//! 中核の型付け（[`crate::value::infer::ir_type_of`]）が拒否するので、誤った変換は黙った誤りにならない。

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

/// 1項の演算子と述語のメソッド名と、IRのキー。
pub open spec fn unary_key(name: Seq<char>) -> Option<Seq<char>> {
    if name == "!"@ {
        Some("not"@)
    } else if name == "some?"@ {
        Some("is_some"@)
    } else if name == "none?"@ {
        Some("is_none"@)
    } else if name == "empty?"@ {
        Some("is_empty"@)
    } else {
        None
    }
}

/// 受け手のない呼び出しで書く関数の名前と、IRのキーと、引数の数。
pub open spec fn function_key(name: Seq<char>) -> Option<(Seq<char>, nat)> {
    if name == "ite"@ {
        Some(("ite"@, 3))
    } else if name == "implies"@ {
        Some(("implies"@, 2))
    } else if name == "some"@ {
        Some(("some"@, 1))
    } else {
        None
    }
}

/// 構文木の式が、シンボルリテラルなら、その名前。
pub open spec fn symbol_of(a: Json) -> Option<Seq<char>> {
    match one(a) {
        Some((k, x)) => if k == "symbol"@ {
            str_of(x)
        } else {
            None
        },
        None => None,
    }
}

/// 構文木の式が、整数リテラルなら、その値。
pub open spec fn integer_of(a: Json) -> Option<i64> {
    match one(a) {
        Some((k, Json::Int(n))) => if k == "integer"@ {
            Some(n)
        } else {
            None
        },
        _ => None,
    }
}

/// IRの式が Enum のラベル `{"enum": {"type": 名前, "variant": ラベル}}` なら、そのラベル。
pub open spec fn enum_variant(e: Json) -> Option<Seq<char>> {
    match one(e) {
        Some((key, o)) => if key == "enum"@ && (get(o, "type"@) matches Some(t) && str_of(t) is Some) {
            match get(o, "variant"@) {
                Some(v) => str_of(v),
                None => None,
            }
        } else {
            None
        },
        None => None,
    }
}

/// `{"field": {"of", "name"}}` の名前が、構文木の引数のシンボル `a` と同じ。
pub open spec fn field_ok(o: Json, a: Json) -> bool {
    symbol_of(a) matches Some(l) && (get(o, "name"@) matches Some(nm) && str_of(nm) == Some(l))
}

/// `{"nth": {"of", "index"}}` の番号が、構文木の引数の整数 `a` と同じ。
pub open spec fn nth_ok(o: Json, a: Json) -> bool {
    integer_of(a) matches Some(n) && get(o, "index"@) == Some(Json::Int(n))
}

/// 構文木の式 `a` は、文脈 `cx` のもとで、IRの式 `e` を表す。
pub open spec fn ast_rel(a: Json, e: Json, cx: AstCtx) -> bool
    decreases a, 5nat,
    via ast_rel_dec
{
    match one(a) {
        Some((k, b)) => node_rel(k, b, e, cx),
        None => false,
    }
}

/// 構文木の節点（種類 `k`、中身 `b`）は、IRの式 `e` を表す。
pub open spec fn node_rel(k: Seq<char>, b: Json, e: Json, cx: AstCtx) -> bool
    decreases b, 4nat,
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
    } else if k == "symbol"@ {
        // Enum のラベル :l は {"enum": {"type": 型, "variant": l}}。型は制約しない（相手の型と合わなければ、
        // 中核の型付けが拒否する）
        str_of(b) matches Some(l) && enum_variant(e) == Some(l)
    } else if k == "array"@ {
        // Tuple の値 [a, b, ...] は {"tuple": [a, b, ...]}
        ir_op(e, "tuple"@) matches Some(ys) && args_rel(b, ys, cx)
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
/// - 受け手のない `f(a, ...)`：[`function_key`] のキーで `{キー: [a, ...]}`
/// - 受け手のある呼び出し：[`method_rel`]
pub open spec fn call_rel(b: Json, e: Json, cx: AstCtx) -> bool
    decreases b, 3nat,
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
        } else if get(b, "receiver"@) == Some(Json::Null) {
            function_key(name) matches Some((key, n)) && args.len() == n && (ir_op(e, key) matches Some(ys) && args_rel(
                at(b, "arguments"@),
                ys,
                cx,
            ))
        } else {
            method_rel(b, name, args, e, cx)
        }
    }
}

/// 受け手 `r` と引数を持つ呼び出しは、IRの式 `e` を表す。
///
/// - `r 演算子 a`：[`binary_key`] のキーで `{キー: [r, a]}`
/// - `r.include?(a)`：`{"contains": [r, a]}`
/// - `!r`、`r.some?`、`r.none?`、`r.empty?`：[`unary_key`] のキーで `{キー: [r]}`
/// - `r[a]`：Map の `{"get": [r, a]}`、List の `{"at": [r, a]}`、Record の `{"field": {"of": r, "name": a}}`（`a` は
///   シンボル）、Tuple の `{"nth": {"of": r, "index": a}}`（`a` は整数）のどれか。受け手の型と合わない選び方は、
///   中核の型付けが拒否する
pub open spec fn method_rel(b: Json, name: Seq<char>, args: Seq<Json>, e: Json, cx: AstCtx) -> bool
    decreases b, 2nat,
{
    match binary_key(name) {
        Some(key) => args.len() == 1 && bin_rel(b, ir_op(e, key), cx),
        None => if name == "include?"@ {
            args.len() == 1 && bin_rel(b, ir_op(e, "contains"@), cx)
        } else if name == "[]"@ {
            args.len() == 1 && (bin_rel(b, ir_op(e, "get"@), cx) || bin_rel(b, ir_op(e, "at"@), cx) || (one(e) matches Some(
                (k, o),
            ) && get(o, "of"@) is Some && receiver_rel(b, at(o, "of"@), cx) && ((k == "field"@ && field_ok(o, args[0])) || (k
                == "nth"@ && nth_ok(o, args[0])))))
        } else {
            unary_key(name) matches Some(key) && args.len() == 0 && (ir_op(e, key) matches Some(ys) && ys.len() == 1
                && receiver_rel(b, ys[0], cx))
        },
    }
}

/// 受け手と1つの引数が、IRのオペランドの配列 `es`（2つ）を表す。
pub open spec fn bin_rel(b: Json, es: Option<Seq<Json>>, cx: AstCtx) -> bool
    decreases b, 1nat,
    via bin_rel_dec
{
    es matches Some(ys) && ys.len() == 2 && receiver_rel(b, ys[0], cx) && get(b, "arguments"@) is Some && args_rel(
        at(b, "arguments"@),
        ys.skip(1),
        cx,
    )
}

/// 呼び出しの受け手が、IRの式 `e` を表す。
pub open spec fn receiver_rel(b: Json, e: Json, cx: AstCtx) -> bool
    decreases b, 0nat,
    via receiver_rel_dec
{
    get(b, "receiver"@) is Some && ast_rel(at(b, "receiver"@), e, cx)
}

/// 式の配列 `j` の各要素が、IRの式の列 `es` を表す。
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
proof fn bin_rel_dec(b: Json, es: Option<Seq<Json>>, cx: AstCtx) {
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
