//! Exercise the unchanged scheduler against a scalar callback on its workers.
use bald_par::{Par, ParIteratorExt};
use rayon::prelude::*;
use rayon::{ThreadPool, ThreadPoolBuilder, WorkerGate};
use std::cell::Cell;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering::SeqCst};
use std::sync::{Arc, Mutex, Weak};
use std::thread::{ThreadId, current};
use std::time::{Duration, Instant};

type Job = extern "C" fn(usize) -> u64;

thread_local! {
    static STATE: Cell<Option<(usize, usize)>> = const { Cell::new(None) };
}

fn wait(condition: impl Fn() -> bool) {
    let start = Instant::now();
    while !condition() {
        assert!(start.elapsed() < Duration::from_secs(10), "the pool stalled");
        std::thread::yield_now();
    }
}

fn workers(pool: &ThreadPool) -> Vec<(ThreadId, usize)> {
    let threads = Par::broadcast(pool, |_, worker| {
        let (index, jobs) = STATE.get().unwrap();
        assert_eq!(index, worker.index());
        assert_eq!(rayon::current_thread_index(), Some(index));
        (current().id(), jobs)
    });
    for (n, entry) in threads.iter().enumerate() {
        assert!(threads[..n].iter().all(|earlier| earlier.0 != entry.0));
    }
    threads
}

fn steal(pool: &ThreadPool) {
    // The installer is busy on the left branch. Only another worker can
    // execute the right branch. A missing wake or steal hits the timeout.
    let arrived = AtomicBool::new(false);
    Par::install(pool, |par| {
        let owner = current().id();
        par.join_context(
            |_, _| wait(|| arrived.load(SeqCst)),
            |_, context| {
                assert!(context.migrated());
                assert_ne!(owner, current().id());
                arrived.store(true, SeqCst);
            },
        )
    });
}

fn jobs<const TRACE: bool>(pool: &ThreadPool, job: Job, count: usize) -> u64 {
    let seen: Vec<_> = (0..if TRACE { count } else { 0 }).map(|_| AtomicBool::new(false)).collect();
    let apply = &|index: usize| {
        if TRACE {
            assert!(!seen[index].swap(true, SeqCst));
            let (worker, n) = STATE.get().unwrap();
            assert_eq!(rayon::current_thread_index(), Some(worker));
            STATE.set(Some((worker, n + 1)));
        }
        job(index)
    };
    let mut output = vec![0u64; count];
    Par::install(pool, |par| {
        let (front, tail) = output.split_at_mut(count / 2);
        let (middle, end) = tail.split_at_mut(count / 4);
        par.join(
            |p| {
                p.into_iter(0..count / 4)
                    .map_par(|q, i| q.join(|_| apply(2 * i), |_| apply(2 * i + 1)))
                    .zip(p.chunks_exact_mut(front, 2))
                    .for_each(|((x, y), pair)| pair.copy_from_slice(&[x, y]));
            },
            |p| {
                p.scope(|_, scope| {
                    for (n, block) in middle.chunks_mut(16).enumerate() {
                        scope.spawn(move |_, _| {
                            for (i, x) in block.iter_mut().enumerate() {
                                *x = apply(count / 2 + 16 * n + i);
                            }
                        });
                    }
                    scope.spawn(|q, _| {
                        q.scope_fifo(|_, fifo| {
                            for (n, block) in end.chunks_mut(16).enumerate() {
                                fifo.spawn_fifo(move |_, _| {
                                    for (i, x) in block.iter_mut().enumerate() {
                                        *x = apply(3 * count / 4 + 16 * n + i);
                                    }
                                });
                            }
                        });
                    });
                });
            },
        );
    });
    assert!(seen.iter().all(|v| v.load(SeqCst)));
    output.into_iter().fold(0u64, |sum, x| sum.rotate_left(5).wrapping_add(x))
}

fn run<const TRACE: bool>(n: usize, count: usize, job: Job) -> u64 {
    let calls = Arc::new(AtomicUsize::new(0));
    let requested = Arc::clone(&calls);
    let gate = Arc::new_cyclic(|weak: &Weak<WorkerGate>| {
        let weak = weak.clone();
        WorkerGate::new(move || {
            if TRACE {
                requested.fetch_add(1, SeqCst);
            }
            weak.upgrade().unwrap().set_tokens(n - 1);
        })
    });
    let threads = Mutex::new(Vec::new());
    let exits = Arc::new(AtomicUsize::new(0));
    let exit_count = Arc::clone(&exits);
    let pool = ThreadPoolBuilder::new()
        .num_threads(n)
        .worker_gate(Some(Arc::clone(&gate)))
        .spawn_handler(|worker| {
            let handle = std::thread::Builder::new().spawn(move || worker.run())?;
            threads.lock().unwrap().push(handle);
            Ok(())
        })
        .start_handler(|i| {
            if TRACE {
                assert!(STATE.replace(Some((i, 0))).is_none());
            }
        })
        .exit_handler(move |i| {
            if TRACE {
                assert_eq!(STATE.take().unwrap().0, i);
                exit_count.fetch_add(1, SeqCst);
            }
        })
        .build()
        .unwrap();
    if TRACE {
        let first = workers(&pool);
        assert_eq!(first.len(), n);
        assert!(first.iter().all(|t| t.1 == 0));
        if n > 1 {
            for _ in 0..3 {
                steal(&pool);
                wait(|| gate.leased() == 0 && gate.tokens() == n - 1);
                assert_eq!(gate.take_idle(Duration::ZERO), Ok(n - 1));
            }
            assert!(calls.load(SeqCst) >= 3);
        }
        let after = workers(&pool);
        assert_eq!(first, after);
    }
    let sum = jobs::<TRACE>(&pool, job, count);
    if TRACE {
        let last = workers(&pool);
        assert_eq!(last.iter().map(|w| w.1).sum::<usize>(), count);
        if n > 1 && count >= 4096 {
            assert!(last.iter().filter(|t| t.1 != 0).count() > 1);
        }
    }
    // Once open, the gate stops updating lease counts. Check quiescence
    // while the budget is still active, then check the actual token return.
    if TRACE {
        wait(|| gate.leased() == 0);
        assert_eq!(gate.open(), n - 1);
    } else {
        gate.open();
    }
    drop(pool);
    for handle in threads.into_inner().unwrap() {
        handle.join().unwrap();
    }
    if TRACE {
        assert_eq!(exits.load(SeqCst), n);
        assert_eq!(gate.tokens(), 0);
    }
    sum
}

#[unsafe(no_mangle)]
pub extern "C" fn scheduler_run(workers: usize, count: usize, trace: bool, job: extern "C" fn(usize) -> u64) -> u64 {
    if !(1..=4).contains(&workers) || !(4..=131072).contains(&count) || !count.is_multiple_of(4) {
        return 0;
    }
    if trace { run::<true>(workers, count, job) } else { run::<false>(workers, count, job) }
}
