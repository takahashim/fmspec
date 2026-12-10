//! fmspec の探索器（仕様書 §3.1、§8）。
//!
//! このcrateは検証の対象外である。探索器は証拠（安全性証明書、またはトレース）を生成するだけで、
//! 判定は必ず中核の判定ゲート `fmspec_core::kernel::gate::decide` が証拠を検査してから返す。
//! 探索器に不具合があっても、誤った `Verified` や `Violated` にはならない。
//! 探索器が内部の不整合（[`Inconsistency`]）を見つけたら、判定ゲートには証拠がないことだけを渡し、
//! 結果は `InternalError` に分類する（仕様書 §8.3）。
//! 探索の完全性、停止性、反例の最短性はテストで検査する（仕様書 §14.1.1）。

pub mod bfs;
pub mod budget;
pub mod check;
mod claim;
mod gate;
pub mod graph;
pub mod inconsistency;
pub mod liveness;
pub mod refine;
pub mod session;
pub mod shrink;
pub mod simulate;
pub mod stop;
pub mod sym;

pub use bfs::{bfs, BfsOptions, SearchResult, Stats};
pub use budget::EvalBudget;
pub use check::{check, check_evidence, sample, Internal, Outcome, Sampled, Status};
pub use gate::{evidence_cost, judge, GateOptions};
pub use graph::{explore, input_of, test_paths, Edge, Graph, GraphOptions, Paths, TestPath};
pub use inconsistency::Inconsistency;
pub use liveness::{leads_to, Counterexample, LeadsTo};
pub use refine::{ref_status, refine, RefOutcome, RefStatus};
pub use session::{
    Covered, InputCheck, Inputs, ModelError, NextInput, Observed, Outcome as PossibleOutcome, Seen, SeenOutput, Session,
};
pub use shrink::{shrink, ShrinkOptions, ShrinkStop, Shrunk};
pub use simulate::{simulate, SimOptions, SimResult, SimStats, PRNG_NAME};
pub use sym::{bfs_sym, check_sym};
