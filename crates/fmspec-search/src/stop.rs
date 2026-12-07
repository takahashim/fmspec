//! 探索と証拠の検査の打ち切り。中断要求と時間の上限を、区切りごとに確かめる。
//!
//! 区切りの間の評価が長く続くこと（再帰的な関数の呼び出しを多く含む式の評価）にも備えて、見張りのスレッドが
//! 中断要求と時間の上限を確かめ、評価の止める旗（`StopFlag`）を立てる。評価器は呼び出しの区切りで旗を読み、
//! 立っていれば、予算が尽きたときと同じく評価を打ち切る（[`watch`]）。
//!
//! 打ち切りの判断は検証の対象外である。打ち切った探索や検査は `Unavailable` を判定ゲートに渡すか、
//! 判定ゲートの検査を `Inconclusive` で終えるので、判断がどう誤っても `Verified` や `Violated` の意味は変わらない。

use fmspec_core::kernel::eval::StopFlag;
use fmspec_core::kernel::evidence::Limit;
use std::cell::RefCell;
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, Mutex};
use std::time::{Duration, Instant};

/// 中断要求か時間の上限に達していれば、その理由。両方なら中断要求を優先する。
/// 時間の上限は、`deadline` の時刻ちょうどで達したものとする。
pub(crate) fn stopped(interrupt: Option<&dyn Fn() -> bool>, deadline: Option<Instant>) -> Option<Limit> {
    if interrupt.is_some_and(|requested| requested()) {
        return Some(Limit::Interrupted);
    }
    if deadline.is_some_and(|at| Instant::now() >= at) {
        return Some(Limit::MaxTime);
    }
    None
}

/// 見張りが中断要求と時間の上限を確かめる間隔。
const WATCH_INTERVAL: Duration = Duration::from_millis(1);

/// 評価の見張り。見張りのスレッドが、止めた理由を `reason` に書いてから旗を立てる。
/// 見張りは、見張られた評価の状態を初めて作ったとき（`armed`）から、中断要求と時間の上限を確かめる。
/// オプションの誤りのように評価を始めずに終わる呼び出しでは、中断要求を問い合わせない。
struct Watch {
    flag: Arc<StopFlag>,
    armed: AtomicBool,
    reason: Mutex<Option<Limit>>,
    deadline: Mutex<Option<Instant>>,
}

thread_local! {
    /// このスレッドの評価を見張る見張り。[`watch`] の間だけ置く。
    static CURRENT: RefCell<Option<Arc<Watch>>> = const { RefCell::new(None) };
}

/// `f` を、中断要求 `interrupt` と、`f` の中で [`set_deadline`] で決めた時間の上限を見張りながら実行する。
/// `f` の中で、探索と証拠の検査の評価（[`crate::EvalBudget`] の見張られた状態）は、中断要求か時間の上限に
/// 達すると、呼び出しの区切りで打ち切られる。見張りのスレッドを作れなければ、見張らずに実行する
/// （打ち切りは区切りごとの確かめだけになる）。
pub fn watch<R>(interrupt: Option<&(dyn Fn() -> bool + Sync)>, f: impl FnOnce() -> R) -> R {
    let w = Arc::new(Watch {
        flag: Arc::new(StopFlag::new()),
        armed: AtomicBool::new(false),
        reason: Mutex::new(None),
        deadline: Mutex::new(None),
    });
    let done = AtomicBool::new(false);
    std::thread::scope(|s| {
        let watcher = std::thread::Builder::new()
            .name("fmspec-watch".to_owned())
            .spawn_scoped(s, || {
                while !done.load(Ordering::Acquire) {
                    if !w.armed.load(Ordering::Acquire) {
                        std::thread::park_timeout(WATCH_INTERVAL);
                        continue;
                    }
                    let deadline = w.deadline.lock().ok().and_then(|d| *d);
                    let interrupt = interrupt.map(|i| i as &dyn Fn() -> bool);
                    if let Some(limit) = stopped(interrupt, deadline) {
                        if let Ok(mut r) = w.reason.lock() {
                            *r = Some(limit);
                        }
                        w.flag.set();
                        return;
                    }
                    std::thread::park_timeout(WATCH_INTERVAL);
                }
            })
            .ok();
        // `f` が panic しても、見張りを止めてからスコープを抜ける。
        struct Finish<'a>(&'a AtomicBool, Option<&'a std::thread::Thread>);
        impl Drop for Finish<'_> {
            fn drop(&mut self) {
                self.0.store(true, Ordering::Release);
                if let Some(t) = self.1 {
                    t.unpark();
                }
                CURRENT.with(|c| c.borrow_mut().take());
            }
        }
        let _finish = Finish(&done, watcher.as_ref().map(|h| h.thread()));
        if watcher.is_some() {
            CURRENT.with(|c| *c.borrow_mut() = Some(Arc::clone(&w)));
        }
        f()
    })
}

/// このスレッドの見張りに、時間の上限の時刻を知らせる。最初に知らせた時刻を使う。見張りがなければ何もしない。
pub fn set_deadline(at: Option<Instant>) {
    let Some(at) = at else { return };
    CURRENT.with(|c| {
        if let Some(w) = c.borrow().as_ref() {
            if let Ok(mut d) = w.deadline.lock() {
                d.get_or_insert(at);
            }
        }
    });
}

/// このスレッドの見張りの止める旗。見張りがなければ `None`。見張りに、確かめ始めるよう知らせる。
pub(crate) fn current_flag() -> Option<Arc<StopFlag>> {
    CURRENT.with(|c| {
        c.borrow().as_ref().map(|w| {
            w.armed.store(true, Ordering::Release);
            Arc::clone(&w.flag)
        })
    })
}

/// 見張りが評価を止めたなら、その理由（中断要求か時間の上限）。
pub(crate) fn stop_reason() -> Option<Limit> {
    CURRENT.with(|c| {
        let w = c.borrow();
        let w = w.as_ref()?;
        if !w.flag.is_set() {
            return None;
        }
        w.reason.lock().ok().and_then(|r| *r)
    })
}

/// 打ち切った評価の理由。見張りが止めたならその理由、そうでなければ評価の予算が尽きた（`EvalBudget`）。
pub(crate) fn abort_limit() -> Limit {
    stop_reason().unwrap_or(Limit::EvalBudget)
}

#[cfg(test)]
mod tests {
    use super::stopped;
    use fmspec_core::kernel::evidence::Limit;
    use std::time::{Duration, Instant};

    #[test]
    fn an_interrupt_takes_precedence_over_the_deadline() {
        let past = Some(Instant::now());
        assert_eq!(stopped(Some(&|| true), past), Some(Limit::Interrupted));
        assert_eq!(stopped(Some(&|| false), past), Some(Limit::MaxTime));
        assert_eq!(stopped(None, past), Some(Limit::MaxTime));
    }

    #[test]
    fn nothing_stops_before_the_deadline() {
        let later = Instant::now().checked_add(Duration::from_secs(3600));
        assert_eq!(stopped(None, later), None);
        assert_eq!(stopped(Some(&|| false), None), None);
        assert_eq!(stopped(None, None), None);
    }
}
