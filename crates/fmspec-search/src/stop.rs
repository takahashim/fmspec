//! 探索と証拠の検査の打ち切り。中断要求と時間の上限を、区切りごとに確かめる。
//!
//! 区切りの間の評価が長く続くこと（再帰的な関数の呼び出しを多く含む式の評価）にも備えて、見張りのスレッドが
//! 中断要求と時間の上限を確かめ、評価を止めるフラグ（`StopFlag`）を立てる。評価器は呼び出しの区切りでフラグを読み、
//! 立っていれば、予算が尽きたときと同じく評価を打ち切る（[`watch`]）。
//!
//! 打ち切りの判断は検証の対象外である。打ち切った探索や検査は `Unavailable` を判定ゲートに渡すか、
//! 判定ゲートの検査を `Inconclusive` で終えるので、判断がどう誤っても `Verified` や `Violated` の意味は変わらない。

use fmspec_core::kernel::eval::StopFlag;
use fmspec_core::kernel::evidence::Limit;
use std::cell::RefCell;
use std::panic::AssertUnwindSafe;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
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

/// 見張りが中断要求を問い合わせる間隔。
const WATCH_INTERVAL: Duration = Duration::from_millis(1);

/// 評価の見張り。止めるときは、止めた理由を `reason` に書いてからフラグを立てる。
///
/// 中断要求は、見張られた評価（[`during`]）が進んでいる間（`armed` が正）だけ、見張りのスレッドが問い合わせる。
/// 問い合わせが真を返したことを、呼び出し側は「中断要求が結果に効いた」と読むことがあるからである
/// （native extension は、そのとき結果を捨てて探索をやり直す）。評価を終えた後に問い合わせると、
/// 中断要求に影響されていない結果まで捨てさせてしまう。
/// 時間の上限は、上限の時刻まで眠るタイマーのスレッドが見張る（[`set_deadline`]）。
struct Watch {
    flag: Arc<StopFlag>,
    armed: AtomicUsize,
    done: AtomicBool,
    reason: Mutex<Option<Limit>>,
    deadline: Mutex<Option<Instant>>,
    timer: Mutex<Option<std::thread::Thread>>,
}

impl Watch {
    /// 理由 `limit` で評価を止める。先に止めた理由があれば、それを残す。
    fn stop(&self, limit: Limit) {
        if let Ok(mut r) = self.reason.lock() {
            r.get_or_insert(limit);
        }
        self.flag.set();
    }
}

thread_local! {
    /// このスレッドの評価を見張る見張り。[`watch`] の間だけ置く。
    static CURRENT: RefCell<Option<Arc<Watch>>> = const { RefCell::new(None) };
}

/// `f` を、中断要求 `interrupt` と、`f` の中で [`set_deadline`] で決めた時間の上限を見張りながら実行する。
/// `f` の中で、探索と証拠の検査の評価（[`crate::EvalBudget::watched`]）は、中断要求か時間の上限に
/// 達すると、呼び出しの区切りで打ち切られる。見張りのスレッドを作れなければ、見張らずに実行する
/// （打ち切りは区切りごとの確かめだけになる）。中断要求がなければ、中断要求の見張りのスレッドは作らない。
pub fn watch<R>(interrupt: Option<&(dyn Fn() -> bool + Sync)>, f: impl FnOnce() -> R) -> R {
    let w = Arc::new(Watch {
        flag: Arc::new(StopFlag::new()),
        armed: AtomicUsize::new(0),
        done: AtomicBool::new(false),
        reason: Mutex::new(None),
        deadline: Mutex::new(None),
        timer: Mutex::new(None),
    });
    std::thread::scope(|s| {
        let watcher = interrupt.and_then(|interrupt| {
            let w = &w;
            std::thread::Builder::new()
                .name("fmspec-watch".to_owned())
                .spawn_scoped(s, move || {
                    while !w.done.load(Ordering::Acquire) {
                        if w.armed.load(Ordering::Acquire) > 0 && interrupt() {
                            w.stop(Limit::Interrupted);
                            return;
                        }
                        std::thread::park_timeout(WATCH_INTERVAL);
                    }
                })
                .ok()
        });
        CURRENT.with(|c| *c.borrow_mut() = Some(Arc::clone(&w)));
        // `f` が panic しても、見張りを止めてからスコープを抜ける（見張りのスレッドは止めるまで終わらない）。
        // 後始末を `Drop` に置くと、unwind の途中で後始末が panic したときにプロセスが落ちるので、
        // panic をいったん受け止めて、後始末のあとで投げ直す。
        let out = std::panic::catch_unwind(AssertUnwindSafe(f));
        w.done.store(true, Ordering::Release);
        if let Some(h) = &watcher {
            h.thread().unpark();
        }
        if let Some(t) = w.timer.lock().ok().and_then(|t| t.clone()) {
            t.unpark();
        }
        CURRENT.with(|c| c.borrow_mut().take());
        out.unwrap_or_else(|p| std::panic::resume_unwind(p))
    })
}

/// このスレッドの見張りに、時間の上限の時刻を知らせ、その時刻に評価を止めるタイマーを動かす。
/// 最初に知らせた時刻を使う。見張りがないか、タイマーのスレッドを作れなければ何もしない。
pub fn set_deadline(at: Option<Instant>) {
    let Some(at) = at else { return };
    let Some(w) = CURRENT.with(|c| c.borrow().clone()) else {
        return;
    };
    let Ok(mut d) = w.deadline.lock() else { return };
    if d.is_some() {
        return;
    }
    *d = Some(at);
    drop(d);
    let timer = Arc::clone(&w);
    let spawned = std::thread::Builder::new()
        .name("fmspec-timer".to_owned())
        .spawn(move || loop {
            if timer.done.load(Ordering::Acquire) {
                return;
            }
            let now = Instant::now();
            if now >= at {
                timer.stop(Limit::MaxTime);
                return;
            }
            std::thread::park_timeout(at - now);
        });
    let Ok(handle) = spawned else { return };
    if let Ok(mut t) = w.timer.lock() {
        *t = Some(handle.thread().clone());
    }
    // 見張りを終えてから時刻を置いたなら、タイマーを起こして終わらせる。
    if w.done.load(Ordering::Acquire) {
        handle.thread().unpark();
    }
}

/// 見張られた評価の間、`f` に止めるフラグを渡して実行する。見張りがなければ `None` を渡す。
pub(crate) fn during<T>(f: impl FnOnce(Option<Arc<StopFlag>>) -> T) -> T {
    let Some(w) = CURRENT.with(|c| c.borrow().clone()) else {
        return f(None);
    };
    w.armed.fetch_add(1, Ordering::AcqRel);
    // `f` が panic しても見張りを解く。`watch` と同じく、後始末は `Drop` に置かない。
    let out = std::panic::catch_unwind(AssertUnwindSafe(|| f(Some(Arc::clone(&w.flag)))));
    w.armed.fetch_sub(1, Ordering::AcqRel);
    out.unwrap_or_else(|p| std::panic::resume_unwind(p))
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
