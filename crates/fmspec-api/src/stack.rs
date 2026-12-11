//! 式の評価を、大きなスタックを持つスレッドで実行する。
//!
//! 再帰的な関数の呼び出しは、評価器を、呼び出しの入れ子の深さだけ再帰させる。深さは評価の予算
//! （`fmspec_search::EvalBudget` の `max_depth`）で抑えるが、1段に使うスタックは、関数の本体の式の入れ子と、
//! ビルドの最適化で変わる。呼び出し側のスレッドのスタック（テストのスレッドや Ruby のスレッドでは 1〜2 MiB）で
//! 足りるとは限らない。
//!
//! スタックの残りを見て評価を打ち切る方法は採らない。打ち切りが呼び出し側のスタックの深さで変わると、
//! 探索で足りた評価が判定ゲートの検査で足りなくなり、探索と判定ゲートが食い違うからである。
//! 代わりに、評価を伴う API を、既定の予算の深さに十分なスタックを持つスレッドで実行する。
//! スタックは仮想メモリの予約で、使った分だけが実際に割り当てられる。

//!
//! スレッドを作れなければ、評価をせずにエラーを返す。呼び出し側のスレッドで評価すると、スタックが足りずに
//! プロセスごと落ちうるからである。
//!
//! 探索と証拠の検査を伴う API は [`run_watched`] を使い、評価のスレッドの中で、中断要求と時間の上限を見張る
//! （`fmspec_search::stop::watch`）。

use crate::Interrupt;
use serde_json::Value;
use std::sync::Mutex;

/// 評価のスレッドのスタックの大きさ。
const EVAL_STACK_BYTES: usize = 256 * 1024 * 1024;

/// `f` を、評価のスレッドで実行する。スレッドを作れなければ、`f` を実行せずにエラーの文言を返す。
/// `f` が panic すれば、呼び出し側のスレッドで panic を続ける。
pub(crate) fn run<R: Send>(f: impl FnOnce() -> R + Send) -> Result<R, String> {
    let slot = Mutex::new(Some(f));
    let take = || slot.lock().ok().and_then(|mut g| g.take());
    let joined = std::thread::scope(|s| {
        std::thread::Builder::new()
            .name("fmspec-eval".to_owned())
            .stack_size(EVAL_STACK_BYTES)
            .spawn_scoped(s, || {
                let f = take();
                f.map(|f| f())
            })
            .map(|h| h.join())
    });
    match joined {
        Ok(Ok(Some(r))) => Ok(r),
        Ok(Err(payload)) => std::panic::resume_unwind(payload),
        Ok(Ok(None)) => Err("the thread that evaluates expressions did not receive the evaluation function".to_owned()),
        Err(e) => Err(format!(
            "cannot create the thread that evaluates expressions (stack {} MiB): {e}",
            EVAL_STACK_BYTES / (1024 * 1024)
        )),
    }
}

/// [`run`] と同じく評価のスレッドで `f` を実行し、その中で中断要求 `interrupt` と時間の上限を見張る。
/// 時間の上限は、`f` の中で `options::deadline` が見張りに知らせる。
pub(crate) fn run_watched<R: Send>(interrupt: Interrupt, f: impl FnOnce() -> R + Send) -> Result<R, String> {
    run(|| fmspec_search::stop::watch(interrupt, f))
}

/// 結果のJSONを返す API の評価を、評価のスレッドで実行する。スレッドを作れなければ、
/// 結果の代わりに `internal_error` の報告を返す。
pub(crate) fn evaluate(f: impl FnOnce() -> Result<Value, String> + Send) -> Result<Value, String> {
    run(f).unwrap_or_else(|message| Ok(crate::report::no_eval_thread(&message)))
}

/// [`evaluate`] と同じく実行し、中断要求 `interrupt` と時間の上限を見張る（[`run_watched`]）。
pub(crate) fn evaluate_watched(
    interrupt: Interrupt,
    f: impl FnOnce() -> Result<Value, String> + Send,
) -> Result<Value, String> {
    run_watched(interrupt, f).unwrap_or_else(|message| Ok(crate::report::no_eval_thread(&message)))
}
