use super::*;
use std::sync::atomic::{AtomicUsize, Ordering};

fn panics(f: impl FnOnce() + std::panic::UnwindSafe) -> String {
    let error = std::panic::catch_unwind(f).expect_err("expected a panic");
    error.downcast_ref::<String>().cloned().or_else(|| error.downcast_ref::<&str>().map(|s| s.to_string())).unwrap()
}

#[test]
fn a_cell_builds_once_and_its_initializer_may_block_again() {
    let (outer, inner) = (Once::new(), Once::new());
    let builds = AtomicUsize::new(0);
    Par::enter(|par| {
        let values: Vec<u32> = par
            .iter(&[1u32, 2, 3, 4][..])
            .map(|&x| {
                *outer.get_or_init(|| {
                    builds.fetch_add(1, Ordering::Relaxed);
                    *inner.get_or_init(|| 10) + 1
                }) + x
            })
            .collect();
        assert_eq!(values, [12, 13, 14, 15]);
    });
    assert_eq!(builds.into_inner(), 1);
}

#[test]
fn nested_parallel_work_gets_its_par_from_the_adapter() {
    let rows: Vec<Vec<u64>> = (0..64).map(|row| (0..1000).map(|x| x * row).collect()).collect();
    let sums: Vec<u64> = Par::enter(|par| par.iter(&rows).map_par(|par, row| par.iter(row).sum()).collect());
    assert_eq!(sums[2], 999_000);
}

#[test]
fn a_race_cell_builds_in_parallel_and_keeps_one_value() {
    let cell = RaceOnce::new();
    let items: Vec<u64> = (0..100_000).collect();
    Par::enter(|par| {
        let sums: Vec<u64> = par
            .into_iter(0..64)
            .map_par(|par, _| *cell.get_or_init(par, |par| par.iter(&items).sum::<u64>()))
            .collect();
        assert!(sums.iter().all(|&sum| sum == 4_999_950_000));
    });
}

#[test]
fn a_static_lazy_builds_once() {
    static TABLE: Lazy<Vec<u32>> = Lazy::new(|| (0..10).collect());
    assert_eq!(Par::enter(|par| par.into_iter(0..100usize).map(|i| TABLE[i % 10]).sum::<u32>()), 450);
}

#[test]
fn a_root_par_inside_an_initializer_panics() {
    let cell = Once::<u32>::new();
    let message = panics(|| {
        _ = cell.get_or_init(|| Par::enter(|par| par.iter(&[1u32][..]).sum()));
    });
    assert!(message.contains("a root Par inside"), "{message}");
}

#[test]
fn direct_rayon_work_inside_an_initializer_panics_before_it_starts() {
    // The shape that hung, reached through code that calls Rayon itself
    // rather than through a `Par`: caught on every run, not only when a
    // worker happens to steal at the wrong moment.
    let cell = Once::<u64>::new();
    let message = panics(|| {
        // rayon-in-once: the test of the run-time check for exactly this.
        _ = cell.get_or_init(|| rayon::join(|| 1, || 2).0);
    });
    assert!(message.contains("parallel work started inside a blocking section"), "{message}");
    // The section closed with the panic: parallel work runs again.
    assert_eq!(Par::enter(|par| par.into_iter(0..1000u64).sum::<u64>()), 499_500);
    assert!(cell.get().is_none());
}

#[test]
fn direct_rayon_work_under_a_lock_panics() {
    let lock = Mutex::new(0u64);
    let message = panics(|| lock.with(|total| *total = rayon::join(|| 1, || 2).1));
    assert!(message.contains("parallel work started inside a blocking section"), "{message}");
    // The lock was taken over after the panic.
    assert_eq!(lock.with(|total| *total), 0);
}

#[test]
fn a_condvar_waits_for_its_condition() {
    let (ready, signal) = (Mutex::new(false), Condvar::new());
    std::thread::scope(|scope| {
        scope.spawn(|| {
            ready.with(|ready| *ready = true);
            signal.notify_all();
        });
        assert!(signal.wait_while(&ready, |ready| !*ready, |ready| *ready));
    });
}

#[test]
fn map_par_keeps_an_indexed_iterator_indexed() {
    use rayon::iter::IndexedParallelIterator;
    let rows: Vec<Vec<u32>> = vec![vec![1, 2], vec![3], vec![]];
    let mut sums = vec![0u32; rows.len()];
    Par::enter(|par| {
        par.iter(&rows).map_par(|par, row| par.iter(row).sum::<u32>()).collect_into_vec(&mut sums);
        let pairs: Vec<(usize, u32)> = par.iter(&rows).map_par(|_, row| row.len() as u32).enumerate().collect();
        assert_eq!(pairs, [(0, 2), (1, 1), (2, 0)]);
    });
    assert_eq!(sums, [3, 3, 0]);
}

#[test]
fn a_turnstile_admits_one_holder_at_a_time() {
    static GATE: Turnstile = Turnstile::new();
    let inside = AtomicUsize::new(0);
    std::thread::scope(|scope| {
        for _ in 0..8 {
            scope.spawn(|| {
                for _ in 0..100 {
                    let _turn = GATE.enter();
                    assert_eq!(inside.fetch_add(1, Ordering::SeqCst), 0);
                    // Holding a turn is no blocking section: parallel work may start.
                    assert_eq!(Par::enter(|par| par.into_iter(0..10u32).sum::<u32>()), 45);
                    inside.fetch_sub(1, Ordering::SeqCst);
                }
            });
        }
    });
}

#[test]
fn yielding_inside_a_lock_panics() {
    // On a worker, where yielding runs other jobs: only the yield is inside the lock.
    let pool = rayon::ThreadPoolBuilder::new().num_threads(2).build().unwrap();
    let message = pool.install(|| {
        let lock = Mutex::new(());
        panics(|| lock.with(|_| _ = rayon::yield_now()))
    });
    assert!(message.contains("parallel work started inside a blocking section"), "{message}");
}

#[test]
fn a_flag_runs_once_blocks_parallel_work_and_stays_poisoned() {
    let flag = OnceFlag::new();
    let message = panics(|| flag.call_once(|| Par::enter(|par| par.iter(&[1u32][..]).for_each(|_| {}))));
    assert!(message.contains("a root Par inside"), "{message}");
    assert!(!flag.is_completed());
    let runs = AtomicUsize::new(0);
    let retry = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        flag.call_once(|| _ = runs.fetch_add(1, Ordering::Relaxed));
    }));
    assert!(retry.is_err());
    assert_eq!(runs.load(Ordering::Relaxed), 0);

    let fresh = OnceFlag::new();
    fresh.call_once(|| _ = runs.fetch_add(1, Ordering::Relaxed));
    fresh.call_once(|| _ = runs.fetch_add(1, Ordering::Relaxed));
    assert!(fresh.is_completed());
    assert_eq!(runs.load(Ordering::Relaxed), 1);
}

#[test]
fn nested_scopes_join_borrowed_work() {
    let mut values = [0; 4];
    let [a, b, c, d] = &mut values;
    Par::enter(|par| {
        par.scope(|_, scope| {
            scope.spawn(|_, inner| inner.spawn(|_, _| *a = 1));
            scope.spawn(|_, _| *b = 2);
        });
        par.in_place_scope_fifo(|_, scope| {
            scope.spawn_fifo(|_, inner| inner.spawn_fifo(|_, _| *c = 3));
            scope.spawn_fifo(|_, _| *d = 4);
        });
    });
    assert_eq!(values, [1, 2, 3, 4]);
}
