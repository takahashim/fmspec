//! 式の評価の予算。関数の呼び出しの入れ子の深さと、1つの式の評価での呼び出しの回数を抑える。
//!
//! 再帰的な関数の呼び出しの回数は引数の値で変わるので、評価回数をモデルから前もって見積もれない。
//! 予算は、1回の評価がスタックを使い切ることと、中断要求や時間の上限を確かめられないほど長く続くことを防ぐ。
//! 予算が尽きた評価は、評価エラーではなく、結果を出せなかったもの（`Limit::EvalBudget`）として扱う。
//! 予算は意味論に現れないので、予算をどう選んでも `Verified` や `Violated` の意味は変わらない。

use crate::inconsistency::Inconsistency;
use fmspec_core::kernel::eval::EvalState;

/// 関数の呼び出しの入れ子の深さの既定の上限。評価器の再帰がスタックを使い切らない程度に抑える。
pub const DEFAULT_MAX_EVAL_DEPTH: u64 = 256;

/// 1つの式（guard、更新、出力、不変条件、契約、終端条件、写像の式）の評価での、関数の呼び出しの回数の既定の上限。
pub const DEFAULT_MAX_EVAL_CALLS: u64 = 10_000_000;

/// 評価の予算。中核は、1つの式の評価を始めるたびに、呼び出しの回数の残りを `max_calls` に戻す。
/// 同じ式を同じ値で評価すれば、探索でも判定ゲートの検査でも同じ回数を使うので、探索で予算が足りた評価は、
/// 判定ゲートの検査でも足りる。
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct EvalBudget {
    /// 関数の呼び出しの入れ子の深さの上限。
    pub max_depth: u64,
    /// 1つの式の評価で、関数の本体を評価する回数の上限（覚えた値の表を引いた呼び出しは数えない）。
    pub max_calls: u64,
}

impl Default for EvalBudget {
    fn default() -> Self {
        Self {
            max_depth: DEFAULT_MAX_EVAL_DEPTH,
            max_calls: DEFAULT_MAX_EVAL_CALLS,
        }
    }
}

/// 評価の予算が尽きた。
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Exhausted;

impl EvalBudget {
    /// 予算を満たした評価の状態。判定ゲートに渡す。
    pub fn state(&self) -> EvalState {
        EvalState::new(self.max_depth, self.max_calls)
    }

    /// 予算を満たした評価の状態で `f` を評価する。予算が尽きたら `Exhausted` を返す。
    pub(crate) fn run<T>(&self, f: impl FnOnce(&mut EvalState) -> T) -> Result<T, Exhausted> {
        let mut st = self.state();
        let r = f(&mut st);
        if st.aborted {
            Err(Exhausted)
        } else {
            Ok(r)
        }
    }
}

/// 探索を途中でやめる理由。不整合（fmspec の不具合）と、評価の予算が尽きたことを区別する。
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum Halt {
    Inconsistent(Inconsistency),
    Exhausted,
}

impl From<Inconsistency> for Halt {
    fn from(i: Inconsistency) -> Self {
        Halt::Inconsistent(i)
    }
}

impl From<Exhausted> for Halt {
    fn from(_: Exhausted) -> Self {
        Halt::Exhausted
    }
}
