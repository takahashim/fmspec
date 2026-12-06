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

use std::sync::Mutex;

/// 評価のスレッドのスタックの大きさ。
const EVAL_STACK_BYTES: usize = 256 * 1024 * 1024;

/// `f` を、評価のスレッドで実行する。スレッドを作れなければ、呼び出し側のスレッドで実行する。
/// `f` が panic すれば、呼び出し側のスレッドで panic を続ける。
pub(crate) fn run<R: Send>(f: impl FnOnce() -> R + Send) -> R {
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
        Ok(Ok(Some(r))) => r,
        Ok(Err(payload)) => std::panic::resume_unwind(payload),
        // スレッドを作れなかった。関数はまだ実行していない。
        Ok(Ok(None)) | Err(_) => match take() {
            Some(f) => f(),
            None => unreachable!("評価の関数は1度だけ実行する"),
        },
    }
}
