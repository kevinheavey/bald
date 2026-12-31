// Exercise the worker pool that actually owns the two-word jobs.
use rayon_core::{ThreadPoolBuilder, current_thread_index, join};
use std::sync::atomic::{
    AtomicUsize,
    Ordering::{AcqRel, Acquire, Release},
};

const COUNT: usize = 4096;
static TAKEN: [AtomicUsize; COUNT] = [const { AtomicUsize::new(0) }; COUNT];
static FINISHED: [AtomicUsize; COUNT] = [const { AtomicUsize::new(0) }; COUNT];
static STARTED: AtomicUsize = AtomicUsize::new(0);
static ENDED: AtomicUsize = AtomicUsize::new(0);
static STOLEN: AtomicUsize = AtomicUsize::new(0);

struct Work(usize);
impl Work {
    fn run(self) {
        assert!(current_thread_index().is_some());
        assert_eq!(TAKEN[self.0].fetch_add(1, AcqRel), 0);
        assert_eq!(FINISHED[self.0].load(Acquire), 0);
    }
}
impl Drop for Work {
    fn drop(&mut self) {
        assert_eq!(TAKEN[self.0].load(Acquire), 1);
        assert_eq!(FINISHED[self.0].fetch_add(1, AcqRel), 0);
    }
}

fn check(workers: usize) {
    assert!(current_thread_index().is_none());
    let pool = ThreadPoolBuilder::new()
        .num_threads(workers)
        .start_handler(|i| {
            assert_eq!(current_thread_index().unwrap(), i);
            assert_eq!(STARTED.fetch_or(1 << i, AcqRel) & (1 << i), 0);
        })
        .exit_handler(|i| {
            assert_eq!(current_thread_index().unwrap(), i);
            assert_eq!(ENDED.fetch_or(1 << i, AcqRel) & (1 << i), 0);
        })
        .build()
        .unwrap();
    assert_eq!(pool.current_num_threads(), workers);
    let indices = pool.broadcast(|b| {
        let i = b.index();
        assert_eq!(i, current_thread_index().unwrap());
        assert_eq!(b.num_threads(), workers);
        i
    });
    for i in 0..workers {
        assert_eq!(indices[i], i);
    }
    let mask = (1 << workers) - 1;
    assert_eq!(STARTED.load(Acquire), mask);
    if workers > 1 {
        // Only another worker can make progress on the right-hand job.
        // The external watchdog bounds a failed hand-off.
        pool.install(|| {
            let owner = current_thread_index().unwrap();
            let (left, right) = join(
                || {
                    while STOLEN.load(Acquire) == 0 {
                        std::thread::yield_now();
                    }
                    17
                },
                || {
                    assert_ne!(current_thread_index().unwrap(), owner);
                    STOLEN.store(1, Release);
                    25
                },
            );
            assert_eq!(left + right, 42);
        });
        assert_eq!(STOLEN.swap(0, AcqRel), 1);
    }
    pool.scope(|s| {
        for pair in 0..COUNT / 4 {
            let a = Work(2 * pair);
            let b = Work(2 * pair + 1);
            s.spawn(move |_| {
                join(move || a.run(), move || b.run());
            });
        }
    });
    std::thread::sleep(std::time::Duration::from_millis(10));
    pool.scope_fifo(|s| {
        for i in COUNT / 2..COUNT {
            let item = Work(i);
            s.spawn_fifo(move |_| item.run());
        }
    });
    assert_eq!(ENDED.load(Acquire), 0);
    drop(pool);
    while ENDED.load(Acquire) != mask {
        std::thread::yield_now();
    }
    assert_eq!(ENDED.swap(0, AcqRel), mask);
    assert_eq!(STARTED.swap(0, AcqRel), mask);
    assert!(current_thread_index().is_none());
    for i in 0..COUNT {
        assert_eq!(TAKEN[i].swap(0, AcqRel), 1);
        assert_eq!(FINISHED[i].swap(0, AcqRel), 1);
    }
    println!("workers={} executed={} dropped={}", workers, COUNT, COUNT);
}

fn main() {
    for n in [1, 2, 4] {
        check(n);
    }
}
