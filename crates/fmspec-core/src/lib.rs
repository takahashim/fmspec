//! fmspec の検証済み中核。
//!
//! このcrateは Verus で検証する。判定（[`kernel::gate::Verdict`]）を返す経路は、すべてここにある。
//! 探索器（BFS など）は別crateに置き、証拠を生成するだけで判定を直接返さない（仕様書 §3.1）。
//!
//! モジュールは、層ごとのフォルダに分けてある。下の層から順に、次のとおりである。
//! フォルダの中のモジュールは、自分より上の層を参照しない（`rake verus:layers` が確かめる）。
//!
//! - [`kernel`]：判定の核。判定（`Verdict`）を作る経路のすべて：中核のモデルと式の意味論、遷移列挙、検査条件、証拠とその検査器、判定ゲート、詳細化、対称性、Model-Based Testing の候補集合。ほかのフォルダに依存しない。
//! - [`value`]：IRの側の値と型。名前を解決したIRのモデル（`SModel`）と値の上の意味論、式の型付け、値の符号化と番号、型の上の実行関数と大きさの条件。
//! - [`slot`]：スロットの式。lowering の部品（式の組み立て、束縛の列、格納、行、番号で選ぶ部品）と、その意味の語彙（`preserve`）、型、等しさ、全域性の条件。
//! - [`preserve`]：lowering が意味を保存することの補題。式の種類ごとに、`lower` の対応するモジュールの証明を置く。
//! - [`lower`]：IRの式から中核の式への lowering。`lowering` の `low` が式の種類ごとのモジュールに振り分ける相互再帰で、このフォルダの中だけで互いを参照する。
//! - [`model`]：モデル全体の lowering。定数、初期状態、不変条件、操作、遷移契約を lower し、lower した中核のモデルの安全性が名前を解決したモデルの安全性と同値であることを示す。
//! - [`ir`]：IRのJSONと、名前を解決したモデルの対応。JSONの読み方、対応の仕様、その検査。IR検証（`crate::kernel::checked::validate`）とは別である。

pub mod ir;
pub mod kernel;
pub mod lower;
pub mod model;
pub mod preserve;
pub mod slot;
pub mod value;
