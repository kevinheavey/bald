#![cfg(test)]

use crate::{ThreadPoolBuildError, ThreadPoolBuilder};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, Barrier};

#[test]
#[cfg_attr(any(target_os = "emscripten", target_family = "wasm"), ignore)]
fn worker_thread_index() {
    let pool = ThreadPoolBuilder::new().num_threads(22).build().unwrap();
    assert_eq!(pool.current_num_threads(), 22);
    assert_eq!(pool.current_thread_index(), None);
    let index = pool.install(|| pool.current_thread_index().unwrap());
    assert!(index < 22);
}

#[test]
#[cfg_attr(any(target_os = "emscripten", target_family = "wasm"), ignore)]
fn start_callback_called() {
    let n_threads = 16;
    let n_called = Arc::new(AtomicUsize::new(0));
    // Wait for all the threads in the pool plus the one running tests.
    let barrier = Arc::new(Barrier::new(n_threads + 1));

    let b = Arc::clone(&barrier);
    let nc = Arc::clone(&n_called);
    let start_handler = move |_| {
        nc.fetch_add(1, Ordering::SeqCst);
        b.wait();
    };

    let conf = ThreadPoolBuilder::new().num_threads(n_threads).start_handler(start_handler);
    let _ = conf.build().unwrap();

    // Wait for all the threads to have been scheduled to run.
    barrier.wait();

    // The handler must have been called on every started thread.
    assert_eq!(n_called.load(Ordering::SeqCst), n_threads);
}

#[test]
#[cfg_attr(any(target_os = "emscripten", target_family = "wasm"), ignore)]
fn exit_callback_called() {
    let n_threads = 16;
    let n_called = Arc::new(AtomicUsize::new(0));
    // Wait for all the threads in the pool plus the one running tests.
    let barrier = Arc::new(Barrier::new(n_threads + 1));

    let b = Arc::clone(&barrier);
    let nc = Arc::clone(&n_called);
    let exit_handler = move |_| {
        nc.fetch_add(1, Ordering::SeqCst);
        b.wait();
    };

    let conf = ThreadPoolBuilder::new().num_threads(n_threads).exit_handler(exit_handler);
    {
        let _ = conf.build().unwrap();
        // Drop the pool so it stops the running threads.
    }

    // Wait for all the threads to have been scheduled to run.
    barrier.wait();

    // The handler must have been called on every exiting thread.
    assert_eq!(n_called.load(Ordering::SeqCst), n_threads);
}

#[test]
#[cfg_attr(any(target_os = "emscripten", target_family = "wasm"), ignore)]
fn handler_panics_handled_correctly() {
    let n_threads = 16;
    let n_called = Arc::new(AtomicUsize::new(0));
    // Wait for all the threads in the pool plus the one running tests.
    let start_barrier = Arc::new(Barrier::new(n_threads + 1));
    let exit_barrier = Arc::new(Barrier::new(n_threads + 1));

    let start_handler = move |_| {
        panic!("ensure panic handler is called when starting");
    };
    let exit_handler = move |_| {
        panic!("ensure panic handler is called when exiting");
    };

    let sb = Arc::clone(&start_barrier);
    let eb = Arc::clone(&exit_barrier);
    let nc = Arc::clone(&n_called);
    let panic_handler = move |_| {
        let val = nc.fetch_add(1, Ordering::SeqCst);
        if val < n_threads {
            sb.wait();
        } else {
            eb.wait();
        }
    };

    let conf = ThreadPoolBuilder::new()
        .num_threads(n_threads)
        .start_handler(start_handler)
        .exit_handler(exit_handler)
        .panic_handler(panic_handler);
    {
        let _ = conf.build().unwrap();

        // Wait for all the threads to start, panic in the start handler,
        // and been taken care of by the panic handler.
        start_barrier.wait();

        // Drop the pool so it stops the running threads.
    }

    // Wait for all the threads to exit, panic in the exit handler,
    // and been taken care of by the panic handler.
    exit_barrier.wait();

    // The panic handler must have been called twice on every thread.
    assert_eq!(n_called.load(Ordering::SeqCst), 2 * n_threads);
}

#[test]
#[cfg_attr(any(target_os = "emscripten", target_family = "wasm"), ignore)]
fn check_config_build() {
    let pool = ThreadPoolBuilder::new().num_threads(22).build().unwrap();
    assert_eq!(pool.current_num_threads(), 22);
}

/// Helper used by check_error_send_sync to ensure ThreadPoolBuildError is Send + Sync
fn _send_sync<T: Send + Sync>() {}

#[test]
fn check_error_send_sync() {
    _send_sync::<ThreadPoolBuildError>();
}

#[allow(deprecated)]
#[test]
#[cfg_attr(any(target_os = "emscripten", target_family = "wasm"), ignore)]
fn configuration() {
    let start_handler = move |_| {};
    let exit_handler = move |_| {};
    let panic_handler = move |_| {};
    let thread_name = move |i| format!("thread_name_{i}");

    // Ensure we can call all public methods on Configuration
    crate::Configuration::new()
        .thread_name(thread_name)
        .num_threads(5)
        .panic_handler(panic_handler)
        .stack_size(4e6 as usize)
        .breadth_first()
        .start_handler(start_handler)
        .exit_handler(exit_handler)
        .build()
        .unwrap();
}

#[test]
#[cfg_attr(any(target_os = "emscripten", target_family = "wasm"), ignore)]
fn default_pool() {
    ThreadPoolBuilder::default().build().unwrap();
}

/// Test that custom spawned threads get their `WorkerThread` cleared once
/// the pool is done with them, allowing them to be used with rayon again
/// later. e.g. WebAssembly want to have their own pool of available threads.
#[test]
#[cfg_attr(any(target_os = "emscripten", target_family = "wasm"), ignore)]
fn cleared_current_thread() -> Result<(), ThreadPoolBuildError> {
    let n_threads = 5;
    let mut handles = vec![];
    let pool = ThreadPoolBuilder::new()
        .num_threads(n_threads)
        .spawn_handler(|thread| {
            let handle = std::thread::spawn(move || {
                thread.run();

                // Afterward, the current thread shouldn't be set anymore.
                assert_eq!(crate::current_thread_index(), None);
            });
            handles.push(handle);
            Ok(())
        })
        .build()?;
    assert_eq!(handles.len(), n_threads);

    pool.install(|| assert!(crate::current_thread_index().is_some()));
    drop(pool);

    // Wait for all threads to make their assertions and exit
    for handle in handles {
        handle.join().unwrap();
    }

    Ok(())
}

#[test]
fn short_idle_search_preserves_nested_work_and_wakeup() {
    for current in [false, true] {
        let builder = ThreadPoolBuilder::new().num_threads(4).short_idle_search(true);
        let pool = if current { builder.use_current_thread().build().unwrap() } else { builder.build().unwrap() };
        for round in 0..16 {
            std::thread::sleep(std::time::Duration::from_millis(1));
            let result = pool.install(|| {
                crate::join(|| crate::join(|| round + 1, || round + 2), || crate::join(|| round + 3, || round + 4))
            });
            assert_eq!(result, ((round + 1, round + 2), (round + 3, round + 4)));
        }
    }
}

#[test]
fn patient_idle_search_preserves_nested_work_and_wakeup() {
    let pool = ThreadPoolBuilder::new().num_threads(4).build().unwrap();
    for round in 0..16 {
        crate::set_patient_idle_search(round % 4 != 3);
        std::thread::sleep(std::time::Duration::from_millis(1));
        let result = pool.install(|| {
            crate::join(|| crate::join(|| round + 1, || round + 2), || crate::join(|| round + 3, || round + 4))
        });
        assert_eq!(result, ((round + 1, round + 2), (round + 3, round + 4)));
    }
    crate::set_patient_idle_search(false);
}

#[test]
fn empty_queue_hint_preserves_nested_work_and_wakeup() {
    for current in [false, true] {
        let builder = ThreadPoolBuilder::new().num_threads(4).skip_empty_stealers(true);
        let pool = if current { builder.use_current_thread().build().unwrap() } else { builder.build().unwrap() };
        for round in 0..16 {
            std::thread::sleep(std::time::Duration::from_millis(1));
            let result = pool.install(|| {
                crate::join(|| crate::join(|| round + 1, || round + 2), || crate::join(|| round + 3, || round + 4))
            });
            assert_eq!(result, ((round + 1, round + 2), (round + 3, round + 4)));
        }
    }
}

#[test]
#[cfg_attr(any(target_os = "emscripten", target_family = "wasm"), ignore)]
fn worker_gate_leases_bound_concurrency() {
    use std::time::Duration;
    let demanded = Arc::new(AtomicUsize::new(0));
    let counter = demanded.clone();
    let gate = Arc::new(crate::WorkerGate::new(move || {
        counter.fetch_add(1, Ordering::Relaxed);
    }));
    let pool = ThreadPoolBuilder::new().num_threads(4).worker_gate(Some(gate.clone())).build().unwrap();
    // Peak number of jobs running at once.
    let peak = |pool: &crate::ThreadPool| {
        let (running, peak) = (AtomicUsize::new(0), AtomicUsize::new(0));
        pool.install(|| {
            crate::scope(|scope| {
                for _ in 0..64 {
                    scope.spawn(|_| {
                        let now = running.fetch_add(1, Ordering::SeqCst) + 1;
                        peak.fetch_max(now, Ordering::SeqCst);
                        std::thread::sleep(Duration::from_millis(1));
                        running.fetch_sub(1, Ordering::SeqCst);
                    });
                }
            })
        });
        peak.into_inner()
    };
    // Without tokens only worker 0 takes work; woken workers ask for tokens.
    assert_eq!(peak(&pool), 1);
    assert!(demanded.load(Ordering::Relaxed) > 0);
    // Broadcasts still reach every worker.
    assert_eq!(pool.broadcast(|context| context.index()), vec![0, 1, 2, 3]);
    gate.add_tokens(1);
    assert!(peak(&pool) <= 2);
    // Leases come back once their workers sleep; idle tokens can be returned.
    let start = std::time::Instant::now();
    loop {
        match gate.take_idle(Duration::ZERO) {
            Ok(1) => break,
            _ => assert!(start.elapsed() < Duration::from_secs(10), "lease never returned"),
        }
        std::thread::sleep(Duration::from_millis(1));
    }
    assert_eq!(gate.tokens(), 0);
    assert_eq!(gate.open(), 0);
    let start = std::time::Instant::now();
    while peak(&pool) < 2 {
        assert!(start.elapsed() < Duration::from_secs(10), "open gate never admitted workers");
    }
    drop(pool);
    // Termination releases workers waiting for a lease.
    let gate = Arc::new(crate::WorkerGate::new(|| {}));
    let pool = ThreadPoolBuilder::new().num_threads(4).worker_gate(Some(gate)).build().unwrap();
    assert_eq!(peak(&pool), 1);
    drop(pool);
}

#[test]
fn worker_gate_leases_to_outside_threads() {
    use std::time::Duration;
    let demanded = Arc::new(AtomicUsize::new(0));
    let counter = demanded.clone();
    let gate = crate::WorkerGate::new(move || {
        counter.fetch_add(1, Ordering::Relaxed);
    });
    // No token: the wait times out, and it asked for one.
    assert!(!gate.lease_for(Duration::from_millis(1)));
    assert_eq!(demanded.load(Ordering::Relaxed), 1);
    gate.add_tokens(1);
    assert!(gate.lease_for(Duration::ZERO));
    assert!(!gate.lease_for(Duration::ZERO));
    // A leased token is not idle; a released one is.
    assert_eq!(gate.take_idle(Duration::ZERO), Err(None));
    gate.release_lease();
    assert_eq!(gate.take_idle(Duration::ZERO), Ok(1));
    assert_eq!(gate.open(), 0);
    assert!(gate.lease_for(Duration::ZERO));
}

#[test]
#[cfg_attr(any(target_os = "emscripten", target_family = "wasm"), ignore)]
fn worker_gate_leases_return_when_a_pool_stops() {
    let gate = Arc::new(crate::WorkerGate::new(|| {}));
    gate.add_tokens(3);
    for _ in 0..20 {
        let exited = Arc::new(AtomicUsize::new(0));
        let counter = exited.clone();
        let pool = ThreadPoolBuilder::new()
            .num_threads(4)
            .worker_gate(Some(gate.clone()))
            .exit_handler(move |_| {
                counter.fetch_add(1, Ordering::SeqCst);
            })
            .build()
            .unwrap();
        // Keep every worker busy, then drop the pool while they still search.
        pool.install(|| {
            crate::scope(|scope| {
                for _ in 0..64 {
                    scope.spawn(|_| std::thread::sleep(std::time::Duration::from_micros(200)));
                }
            })
        });
        drop(pool);
        let start = std::time::Instant::now();
        while exited.load(Ordering::SeqCst) < 4 {
            assert!(start.elapsed() < std::time::Duration::from_secs(10), "workers did not stop");
            std::thread::yield_now();
        }
        // Every lease came back: all three tokens are free again.
        assert_eq!(gate.take_idle(std::time::Duration::ZERO), Ok(3));
        gate.add_tokens(3);
    }
}

/// Regression tests from an independent review of the worker gate.
mod gate_review {
    use crate::{ThreadPoolBuilder, WorkerGate};
    use std::sync::atomic::{AtomicUsize, Ordering};
    use std::sync::{mpsc, Arc, Mutex};
    use std::time::{Duration, Instant};

    /// A token freed by another holder wakes a worker waiting for one.
    #[test]
    #[cfg_attr(any(target_os = "emscripten", target_family = "wasm"), ignore)]
    fn released_lease_wakes_a_waiting_worker() {
        let gate = Arc::new(WorkerGate::new(|| {}));
        gate.add_tokens(1);
        assert!(gate.lease_for(Duration::ZERO));
        let pool = ThreadPoolBuilder::new().num_threads(2).worker_gate(Some(gate.clone())).build().unwrap();
        let start = Instant::now();
        let releaser = gate.clone();
        let helper = std::thread::spawn(move || {
            std::thread::sleep(Duration::from_millis(50));
            releaser.release_lease();
        });
        let second = Mutex::new(None);
        pool.install(|| {
            crate::join(
                || std::thread::sleep(Duration::from_millis(400)),
                || *second.lock().unwrap() = Some(start.elapsed()),
            )
        });
        helper.join().unwrap();
        assert!(second.into_inner().unwrap().unwrap() < Duration::from_millis(300));
    }

    /// Workers stop waiting for tokens once the work they saw is gone.
    #[test]
    #[cfg_attr(any(target_os = "emscripten", target_family = "wasm"), ignore)]
    fn waiting_ends_with_the_work() {
        let gate = Arc::new(WorkerGate::new(|| {}));
        let pool = ThreadPoolBuilder::new().num_threads(4).worker_gate(Some(gate.clone())).build().unwrap();
        pool.install(|| {
            crate::scope(|scope| {
                for _ in 0..16 {
                    scope.spawn(|_| std::thread::sleep(Duration::from_millis(1)));
                }
            })
        });
        let start = Instant::now();
        while gate.wanted() != 0 {
            assert!(start.elapsed() < Duration::from_secs(5), "{gate:?}");
            std::thread::sleep(Duration::from_millis(5));
        }
    }

    /// An idle polled pool does not keep re-running its demand.
    #[test]
    #[cfg_attr(any(target_os = "emscripten", target_family = "wasm"), ignore)]
    fn idle_polled_pool_stops_asking() {
        let calls = Arc::new(AtomicUsize::new(0));
        let counter = calls.clone();
        let gate = Arc::new(WorkerGate::polled(Duration::from_millis(1), move || {
            counter.fetch_add(1, Ordering::Relaxed);
        }));
        let pool = ThreadPoolBuilder::new().num_threads(8).worker_gate(Some(gate.clone())).build().unwrap();
        pool.install(|| {
            crate::scope(|scope| {
                for _ in 0..64 {
                    scope.spawn(|_| std::thread::sleep(Duration::from_millis(1)));
                }
            })
        });
        std::thread::sleep(Duration::from_millis(200));
        let before = calls.load(Ordering::Relaxed);
        std::thread::sleep(Duration::from_millis(500));
        assert!(calls.load(Ordering::Relaxed) - before < 50, "{gate:?}");
    }

    /// A caller-owned worker 0 is not always in the pool: such pools are not
    /// gated, so a spawned job runs while the caller waits elsewhere.
    #[test]
    #[cfg_attr(any(target_os = "emscripten", target_family = "wasm"), ignore)]
    fn caller_owned_pools_are_not_gated() {
        let ran = std::thread::spawn(|| {
            let gate = Arc::new(WorkerGate::new(|| {}));
            let pool =
                ThreadPoolBuilder::new().num_threads(2).use_current_thread().worker_gate(Some(gate)).build().unwrap();
            let (send, receive) = mpsc::channel();
            pool.spawn(move || send.send(()).unwrap());
            let ran = receive.recv_timeout(Duration::from_secs(5)).is_ok();
            if !ran {
                pool.install(|| ());
            }
            std::mem::forget(pool);
            ran
        })
        .join()
        .unwrap();
        assert!(ran);
    }

    /// A job that blocks outside Rayon on a job only a gated worker could
    /// run still completes: a waiting worker sees no progress and proceeds.
    #[test]
    #[cfg_attr(any(target_os = "emscripten", target_family = "wasm"), ignore)]
    fn blocked_pool_does_not_stall() {
        let gate = Arc::new(WorkerGate::new(|| {}));
        let pool = ThreadPoolBuilder::new().num_threads(2).worker_gate(Some(gate)).build().unwrap();
        let start = Instant::now();
        pool.install(|| {
            let (send, receive) = mpsc::channel();
            crate::spawn(move || send.send(()).unwrap());
            // Worker 0 waits on a channel, not on Rayon.
            receive.recv_timeout(Duration::from_secs(5)).expect("spawned job never ran");
        });
        assert!(start.elapsed() < Duration::from_secs(2));
    }

    /// An unleased worker in a nested wait does not spin while an injected
    /// job it may not take waits for worker 0.
    #[test]
    #[cfg(unix)]
    fn nested_wait_does_not_spin() {
        fn thread_cpu() -> f64 {
            use nix::time::{clock_gettime, ClockId};
            let time = clock_gettime(ClockId::from_raw(libc::CLOCK_THREAD_CPUTIME_ID)).unwrap();
            time.tv_sec() as f64 + time.tv_nsec() as f64 / 1e9
        }
        let gate = Arc::new(WorkerGate::new(|| {}));
        let pool = Arc::new(ThreadPoolBuilder::new().num_threads(2).worker_gate(Some(gate)).build().unwrap());
        let injecting = pool.clone();
        let injector = std::thread::spawn(move || {
            std::thread::sleep(Duration::from_millis(100));
            let (send, receive) = mpsc::channel();
            injecting.spawn(move || send.send(()).unwrap());
            receive.recv().unwrap();
        });
        let spent = Mutex::new(0.0);
        pool.broadcast(|context| {
            if context.index() == 1 {
                let cpu = thread_cpu();
                crate::join(
                    || std::thread::sleep(Duration::from_millis(30)),
                    || std::thread::sleep(Duration::from_millis(600)),
                );
                *spent.lock().unwrap() = thread_cpu() - cpu;
            }
        });
        injector.join().unwrap();
        // Worker 1 slept 30 ms, then waited (not spun) for worker 0's 600 ms.
        assert!(spent.into_inner().unwrap() < 0.25);
    }

    fn spin(time: Duration) {
        let start = Instant::now();
        while start.elapsed() < time {
            std::hint::spin_loop();
        }
    }

    fn tree(depth: u32, running: &AtomicUsize, peak: &AtomicUsize, leaf: Duration) {
        if depth == 0 {
            peak.fetch_max(running.fetch_add(1, Ordering::SeqCst) + 1, Ordering::SeqCst);
            spin(leaf);
            running.fetch_sub(1, Ordering::SeqCst);
        } else {
            crate::join(|| tree(depth - 1, running, peak, leaf), || tree(depth - 1, running, peak, leaf));
        }
    }

    /// Worker 0 working through a join tree is progress, not a stall: no
    /// waiting worker borrows a lease.
    #[test]
    #[cfg_attr(any(target_os = "emscripten", target_family = "wasm"), ignore)]
    fn join_tree_keeps_the_budget() {
        let gate = Arc::new(WorkerGate::new(|| {}));
        let pool = ThreadPoolBuilder::new().num_threads(4).worker_gate(Some(gate)).build().unwrap();
        let (running, peak) = (AtomicUsize::new(0), AtomicUsize::new(0));
        pool.install(|| tree(9, &running, &peak, Duration::from_micros(1000)));
        assert_eq!(peak.into_inner(), 1);
    }

    /// Long jobs, starting further apart than the stall check, borrow at
    /// most one lease beyond the budget.
    #[test]
    #[cfg_attr(any(target_os = "emscripten", target_family = "wasm"), ignore)]
    fn long_jobs_borrow_at_most_one_lease() {
        let gate = Arc::new(WorkerGate::new(|| {}));
        let pool = ThreadPoolBuilder::new().num_threads(8).worker_gate(Some(gate)).build().unwrap();
        let (running, peak) = (AtomicUsize::new(0), AtomicUsize::new(0));
        pool.install(|| {
            crate::scope(|scope| {
                for _ in 0..16 {
                    scope.spawn(|_| {
                        peak.fetch_max(running.fetch_add(1, Ordering::SeqCst) + 1, Ordering::SeqCst);
                        spin(Duration::from_millis(100));
                        running.fetch_sub(1, Ordering::SeqCst);
                    });
                }
            })
        });
        assert!(peak.into_inner() <= 2);
    }

    /// The stall check still rescues a blocked pool when the budget was
    /// lowered under a lease held elsewhere (leased above tokens).
    #[test]
    #[cfg_attr(any(target_os = "emscripten", target_family = "wasm"), ignore)]
    fn stall_check_works_over_a_lowered_budget() {
        let gate = Arc::new(WorkerGate::new(|| {}));
        gate.set_tokens(1);
        assert!(gate.lease_for(Duration::ZERO));
        gate.set_tokens(0);
        let pool = ThreadPoolBuilder::new().num_threads(2).worker_gate(Some(gate.clone())).build().unwrap();
        let rescued = pool.install(|| {
            let (send, receive) = mpsc::channel();
            crate::spawn(move || send.send(()).unwrap());
            let rescued = receive.recv_timeout(Duration::from_secs(2)).is_ok();
            if !rescued {
                gate.release_lease();
                receive.recv().unwrap();
            }
            rescued
        });
        assert!(rescued);
    }

    /// Token churn, outside leases and a mid-run open keep pools correct.
    #[test]
    #[cfg_attr(any(target_os = "emscripten", target_family = "wasm"), ignore)]
    fn gate_churn_stress() {
        let gate = Arc::new(WorkerGate::new(|| {}));
        let churning = gate.clone();
        let stop = Arc::new(std::sync::atomic::AtomicBool::new(false));
        let stopping = stop.clone();
        let churn = std::thread::spawn(move || {
            let mut round = 0usize;
            while !stopping.load(Ordering::Relaxed) {
                round += 1;
                match round % 4 {
                    0 => churning.add_tokens(1),
                    1 => drop(churning.take_idle(Duration::ZERO)),
                    2 => churning.set_tokens(round % 3),
                    _ => {
                        if churning.lease_for(Duration::from_micros(50)) {
                            churning.release_lease();
                        }
                    }
                }
                std::thread::sleep(Duration::from_micros(100));
            }
        });
        for round in 0..200 {
            let pool = ThreadPoolBuilder::new().num_threads(6).worker_gate(Some(gate.clone())).build().unwrap();
            let sum = pool.install(|| {
                let total = AtomicUsize::new(0);
                crate::scope(|scope| {
                    for _ in 0..50 {
                        scope.spawn(|_| {
                            let (a, b) = crate::join(|| 1, || crate::join(|| 1, || 1).0);
                            total.fetch_add(a + b, Ordering::Relaxed);
                        });
                    }
                });
                total.into_inner()
            });
            assert_eq!(sum, 100);
            assert_eq!(pool.broadcast(|context| context.index()).len(), 6);
            if round == 150 {
                gate.open();
            }
        }
        stop.store(true, Ordering::Relaxed);
        churn.join().unwrap();
    }
}
