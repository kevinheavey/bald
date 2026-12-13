//! Check the controller's waits and notifications under Loom's scheduler.
//! The real mutex and condvar adapters still run in the native unit tests.
#![cfg(all(target_os = "linux", target_arch = "x86_64"))]

use loom::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use loom::sync::{Arc, Condvar, Mutex};
use loom::thread;
use std::cell::Cell;
use std::sync::atomic::AtomicUsize as Counter;

include!("../src/control.rs");

// Match bald_par's closure API using Loom primitives. In particular, a
// wake must reacquire the same mutex and recheck the production predicate.
trait With<T> {
    fn with<R>(&self, f: impl FnOnce(&mut T) -> R) -> R;
}

impl<T> With<T> for Mutex<T> {
    fn with<R>(&self, f: impl FnOnce(&mut T) -> R) -> R {
        f(&mut self.lock().unwrap())
    }
}

trait WaitWhile {
    fn wait_while(&self, lock: &Mutex<()>, condition: impl FnMut(&mut ()) -> bool, done: impl FnOnce(&mut ()));
}

impl WaitWhile for Condvar {
    fn wait_while(&self, lock: &Mutex<()>, mut condition: impl FnMut(&mut ()) -> bool, done: impl FnOnce(&mut ())) {
        let mut guard = lock.lock().unwrap();
        while condition(&mut guard) {
            guard = self.wait(guard).unwrap();
        }
        done(&mut guard);
    }
}

loom::thread_local! {
    static CHECKS: Cell<usize> = Cell::new(0);
}

mod tests {
    pub(super) fn checking_predicate() {
        super::CHECKS.with(|n| n.set(n.get() + 1));
    }
}

// Record completed schedules outside the model, without introducing a
// barrier that orders the workers with the signal. Require all three
// witnesses, even if the developer normally limits Loom's search.
fn explore(name: &str, scenario: impl Fn() -> usize + Send + Sync + 'static) {
    let counts = std::sync::Arc::new([const { Counter::new(0) }; 3]);
    let witness = counts.clone();
    let mut model = loom::model::Builder::new();
    model.max_threads = 3;
    model.max_permutations = None;
    model.max_duration = None;
    model.preemption_bound = None;
    model.checkpoint_file = None;
    model.check(move || {
        witness[scenario()].fetch_add(1, Ordering::Relaxed);
    });
    let counts = counts.each_ref().map(|n| n.load(Ordering::Relaxed));
    eprintln!("{name}: executions with zero, one and two waits = {counts:?}");
    assert!(!counts.contains(&0), "{name}: missing interleavings");
}

// A second predicate evaluation witnesses an actual wait. No extra
// notification or timeout may rescue a worker that missed the signal.
fn race(
    control: &Arc<Control>,
    worker: impl Fn(&Control, bool) + Copy + Send + 'static,
    signal: impl FnOnce(&Control),
) -> usize {
    let workers = [false, true].map(|reused| {
        let c = control.clone();
        thread::spawn(move || {
            worker(&c, reused);
            CHECKS.with(|n| n.get() - 1)
        })
    });
    signal(control);
    workers.into_iter().map(|t| t.join().unwrap()).sum()
}

#[test]
fn deferred_start() {
    for stop in [false, true] {
        explore(if stop { "stop before start" } else { "resume" }, move || {
            race(
                &Arc::new(Control::new(0).with_deferred_start()),
                move |c, _| {
                    c.wait_for_start();
                    assert_eq!(c.stopped(), stop);
                    assert_eq!(c.deferred_start.load(Ordering::Acquire), stop);
                },
                |c| if stop { c.stop() } else { c.resume() },
            )
        });
    }
}

#[test]
fn progress_at_the_limit() {
    for stop in [false, true] {
        explore(if stop { "stop at limit" } else { "settle" }, move || {
            race(
                &Arc::new(Control::new(4096)),
                move |c, reused| {
                    c.wait_for_progress(4096, reused);
                    assert_eq!(c.stopped(), stop);
                    assert_eq!(c.limit.load(Ordering::Acquire), if stop { 4096 } else { 8192 });
                },
                |c| if stop { c.stop() } else { c.settle_at(8192) },
            )
        });
    }
}

#[test]
fn growth_request_at_the_file_end() {
    let file = tempfile::tempfile().unwrap();
    explore("growth request", move || {
        file.set_len(4096).unwrap();
        let control = Arc::new(Control::growable(8192, 4096, file.try_clone().unwrap()));
        let waits = race(
            &control,
            |c, reused| {
                c.wait_for_progress(4096, reused);
                assert_eq!(c.requested.load(Ordering::Acquire), 8192);
                assert_eq!(c.file_len(), Some(4096));
            },
            |c| c.grow_to(|| 8192),
        );
        // Extend only after both workers returned. Its notification must
        // not mask a missed wake from the request itself.
        control.extend();
        assert_eq!(control.file_len(), Some(8192));
        waits
    });
}

#[test]
fn a_wake_without_releasing_the_hold_rechecks_the_predicate() {
    explore("fast hold", || {
        let control = Arc::new(Control::new(8192));
        control.hold_while_fast(4096, 1);
        // Reused pages bypass the hold, even before any release.
        control.wait_for_progress(4096, true);
        let worker = control.clone();
        let fresh = thread::spawn(move || {
            worker.wait_for_progress(4096, false);
            assert_eq!(worker.fast_hold.limit(), usize::MAX);
            CHECKS.with(|n| n.get() - 1)
        });
        control.reach(8192);
        control.settle_at(8192);
        // Two waits here means the same worker woke, checked again and
        // slept until settlement.
        fresh.join().unwrap()
    });
}

// The preparing thread waits first. Once resumed it may create a worker
// while the layout thread is already publishing progress or cancelling.
#[test]
fn resume_then_reach_or_stop() {
    for stop in [false, true] {
        explore(if stop { "resume then stop" } else { "resume then reach" }, move || {
            let layout = Arc::new(Control::new(0).with_deferred_start());
            let control = layout.clone();
            let preparing = thread::spawn(move || {
                control.wait_for_start();
                assert!(!control.deferred_start.load(Ordering::Acquire));
                let initial = CHECKS.with(|n| n.get() - 1);
                if control.stopped() {
                    assert!(stop);
                    return initial;
                }
                let worker = thread::spawn(move || {
                    control.wait_for_progress(0, false);
                    assert_eq!(control.stopped(), stop);
                    assert_eq!(control.limit.load(Ordering::Acquire), if stop { 0 } else { 4096 });
                    CHECKS.with(|n| n.get() - 1)
                });
                initial + worker.join().unwrap()
            });
            layout.resume();
            if stop {
                layout.stop();
            } else {
                layout.reach(4096);
            }
            preparing.join().unwrap()
        });
    }
}
