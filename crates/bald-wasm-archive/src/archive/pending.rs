//! Bounded speculative work whose results are consumed in selection order.
use hashbrown::HashMap;
use std::sync::{
    Arc,
    atomic::{AtomicUsize, Ordering},
    mpsc,
};

pub struct Pending<T> {
    entries: HashMap<usize, mpsc::Receiver<T>>,
    active: Arc<AtomicUsize>,
    limit: usize,
}

struct Running(Arc<AtomicUsize>);
impl Drop for Running {
    fn drop(&mut self) {
        self.0.fetch_sub(1, Ordering::Relaxed);
    }
}

impl<T> Pending<T> {
    pub fn new(limit: usize) -> Self {
        Self { entries: HashMap::new(), active: Arc::new(AtomicUsize::new(0)), limit }
    }
    pub fn contains_key(&self, index: &usize) -> bool {
        self.entries.contains_key(index)
    }
    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    pub fn len(&self) -> usize {
        self.entries.len()
    }
    pub fn available(&self) -> usize {
        self.limit.saturating_sub(self.active.load(Ordering::Relaxed))
    }
    pub fn insert<'scope>(
        &mut self,
        scope: bald_par::ScopeFifo<'_, 'scope>,
        index: usize,
        job: impl FnOnce() -> T + Send + 'scope,
    ) -> bool
    where
        T: Send + 'scope,
    {
        if self.available() == 0 || self.entries.contains_key(&index) {
            return false;
        }
        // Only the coordinator inserts jobs. Concurrent completion can only
        // increase available capacity, so the relaxed counter is conservative.
        self.active.fetch_add(1, Ordering::Relaxed);
        let running = Running(self.active.clone());
        let (sender, receiver) = mpsc::sync_channel(1);
        self.entries.insert(index, receiver);
        scope.spawn_fifo(move |_, _| {
            let _running = running;
            // A single result fits without waiting, even if never selected.
            // On panic this sole sender drops, releasing a waiting consumer.
            let _ = sender.send(job());
        });
        true
    }
    pub fn remove(&mut self, par: &bald_par::Par, index: &usize) -> Option<T> {
        self.entries.remove(index).map(|receiver| {
            // A two-worker process uses its caller as one pool worker. Help
            // queued parses while waiting instead of idling half the pool.
            // In a larger pool leave them to the others, unless none comes:
            // Rayon may wake nobody for a job in this worker's own queue.
            let help_all = self.limit <= 4;
            if !help_all && let Ok(value) = receiver.recv_timeout(std::time::Duration::from_millis(1)) {
                return value;
            }
            // Outside a worker, or once only running jobs remain, the channel
            // can wait without spinning.
            loop {
                match receiver.try_recv() {
                    Ok(value) => return value,
                    Err(mpsc::TryRecvError::Disconnected) => panic!("archive parse worker stopped"),
                    Err(mpsc::TryRecvError::Empty) => {}
                }
                let helped = if help_all { par.yield_now() } else { par.yield_local() };
                if helped != Some(rayon::Yield::Executed) {
                    break;
                }
            }
            receiver.recv().expect("archive parse worker stopped")
        })
    }
}

/// Runs `operation` in a FIFO scope of `pool`, if there is one, handing it
/// the pool and the scope together.
pub fn scoped<'scope, R>(
    par: &bald_par::Par,
    pool: Option<&rayon::ThreadPool>,
    operation: impl FnOnce(Option<(&rayon::ThreadPool, bald_par::ScopeFifo<'_, 'scope>)>) -> R,
) -> R {
    match pool {
        Some(pool) => par.in_place_scope_fifo_in(pool, |_, scope| operation(Some((pool, scope)))),
        None => operation(None),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn queue_bounds_live_work_and_keeps_selected_results_and_errors() {
        let pool = rayon::ThreadPoolBuilder::new().num_threads(2).build().unwrap();
        let gate = Arc::new(bald_par::Barrier::new(3));
        let mut pending = Pending::new(2);
        bald_test_support_par::par(|par| {
            scoped(par, Some(&pool), |scope| {
                let scope = scope.unwrap().1;
                let first_gate = gate.clone();
                assert!(pending.insert(scope, 10, move || {
                    first_gate.wait();
                    Ok(10)
                }));
                let second_gate = gate.clone();
                assert!(pending.insert(scope, 20, move || {
                    second_gate.wait();
                    Err("second")
                }));
                assert!(!pending.insert(scope, 30, || Ok(30)));
                assert!(!pending.insert(scope, 10, || Ok(999)));
                assert_eq!(pending.len(), 2);
                gate.wait();
                assert_eq!(bald_test_support_par::par(|par| pending.remove(par, &20)), Some(Err("second")));
                assert_eq!(bald_test_support_par::par(|par| pending.remove(par, &10)), Some(Ok(10)));
                assert_eq!(bald_test_support_par::par(|par| pending.remove(par, &10)), None);
            })
        });
        assert_eq!(pending.available(), 2);
        // A completed speculative error can be discarded without reporting it.
        bald_test_support_par::par(|par| {
            scoped(par, Some(&pool), |scope| {
                assert!(pending.insert(scope.unwrap().1, 40, || Err("unselected")));
            })
        });
        assert_eq!(pending.available(), 2);
        drop(pending);
        assert_eq!(
            bald_test_support_par::par(|par| scoped(par, None, |scope| {
                assert!(scope.is_none());
                42
            })),
            42
        );
    }

    #[test]
    fn waiting_caller_executes_jobs_without_another_worker() {
        let pool = rayon::ThreadPoolBuilder::new().num_threads(1).build().unwrap();
        bald_test_support_par::install(&pool, |_| {
            let mut pending = Pending::new(2);
            bald_test_support_par::par(|par| {
                scoped(par, Some(&pool), |scope| {
                    assert!(pending.insert(scope.unwrap().1, 0, || 10));
                    assert!(pending.insert(scope.unwrap().1, 1, || 20));
                    assert_eq!(bald_test_support_par::par(|par| pending.remove(par, &1)), Some(20));
                    assert_eq!(bald_test_support_par::par(|par| pending.remove(par, &0)), Some(10));
                })
            });
            assert_eq!(pending.available(), 2);
        });
    }

    #[test]
    fn panicking_job_disconnects_consumer_and_scope_joins() {
        let pool = rayon::ThreadPoolBuilder::new().num_threads(2).build().unwrap();
        let mut pending = Pending::<()>::new(2);
        let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            bald_test_support_par::par(|par| {
                scoped(par, Some(&pool), |scope| {
                    assert!(pending.insert(scope.unwrap().1, 0, || panic!("worker failure")));
                    bald_test_support_par::par(|par| pending.remove(par, &0));
                })
            });
        }));
        assert!(result.is_err());
        assert_eq!(pending.available(), 2);
    }

    /// A pool may wake nobody for the parses its own worker queues, and then
    /// that worker must run them, however many workers there are.
    #[test]
    fn waiting_caller_runs_the_jobs_no_other_worker_took() {
        let pool = rayon::ThreadPoolBuilder::new().num_threads(3).build().unwrap();
        let (busy, started) = mpsc::channel();
        let finish = [(); 2].map(|()| {
            let (finish, finished) = mpsc::channel::<()>();
            let busy = busy.clone();
            #[expect(clippy::disallowed_methods, reason = "a test's root")]
            bald_par::Par::spawn_on(&pool, move |_| {
                busy.send(()).unwrap();
                let _ = finished.recv();
            });
            finish
        });
        started.iter().take(2).for_each(drop);
        // Without the caller's help, the link would wait for ever.
        let (done, waited) = mpsc::channel();
        let watch = std::thread::spawn(move || {
            let result = waited.recv_timeout(std::time::Duration::from_secs(20));
            drop(finish);
            result.is_ok()
        });
        bald_test_support_par::install(&pool, |par| {
            let mut pending = Pending::new(6);
            scoped(par, Some(&pool), |scope| {
                assert!(pending.insert(scope.unwrap().1, 0, || 10));
                assert!(pending.insert(scope.unwrap().1, 1, || 20));
                assert_eq!(bald_test_support_par::par(|par| pending.remove(par, &1)), Some(20));
                assert_eq!(bald_test_support_par::par(|par| pending.remove(par, &0)), Some(10));
            });
        });
        let _ = done.send(());
        assert!(watch.join().unwrap(), "the parses waited for the busy workers");
    }
}
