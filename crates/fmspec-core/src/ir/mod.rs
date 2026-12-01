//! IRのJSONと、名前を解決したモデルの対応。JSONの読み方、対応の仕様、その検査。IR検証（`crate::kernel::checked::validate`）とは別である。
//!
//! - [`ir`]、[`ir_check`]：IRのJSONと名前を解決したモデルの対応（仕様）と、その検査
//! - [`ir_json`]：IRのJSONの木（`Json`）の読み方と、名前の表
//! - [`ast`]、[`ast_check`]：`invariant_ast` の構文木とIRのJSONの対応（仕様）と、その検査
//! - [`ast_expand`]：`define_ast` の定義の展開（仕様と検査）

pub mod ast;
pub mod ast_check;
pub mod ast_expand;
pub mod ir;
pub mod ir_check;
pub mod ir_json;
