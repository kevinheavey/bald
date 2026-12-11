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
        let values = par.map(&[1, 2, 3, 4], 1, |par, &x| {
            *outer.get_or_init(par.seq(), |seq| {
                builds.fetch_add(1, Ordering::Relaxed);
                *inner.get_or_init(seq, |_| 10) + 1
            }) + x
        });
        assert_eq!(values, [12, 13, 14, 15]);
    });
    assert_eq!(builds.into_inner(), 1);
}

#[test]
fn a_race_cell_builds_in_parallel_and_keeps_one_value() {
    let cell = RaceOnce::new();
    let items: Vec<u64> = (0..100_000).collect();
    Par::enter(|par| {
        let sums = par.map(&[(); 64], 1, |par, _| {
            *cell.get_or_init(par, |par| par.map(&items, 1024, |_, &x| x).iter().sum::<u64>())
        });
        assert!(sums.iter().all(|&sum| sum == 4_999_950_000));
    });
}

#[test]
fn a_root_par_inside_an_initializer_panics() {
    let cell = Once::<u32>::new();
    let message = panics(|| {
        Seq::enter(|seq| _ = cell.get_or_init(seq, |_| Par::enter(|par| par.map(&[1u32], 1, |_, &x| x)[0])));
    });
    assert!(message.contains("Par::enter inside"), "{message}");
}

#[test]
fn direct_rayon_work_inside_an_initializer_panics_before_it_starts() {
    // The shape that hung, reached through code that calls Rayon itself
    // rather than through a `Par`: caught on every run, not only when a
    // worker happens to steal at the wrong moment.
    let cell = Once::<u64>::new();
    let message = panics(|| {
        Seq::enter(|seq| {
            // rayon-in-once: the test of the run-time check for exactly this.
            _ = cell.get_or_init(seq, |_| (0..1_000_000u64).into_par_iter().sum());
        });
    });
    assert!(message.contains("parallel work started inside a blocking section"), "{message}");
    // The section closed with the panic: parallel work runs again.
    assert_eq!((0..1000u64).into_par_iter().sum::<u64>(), 499_500);
    assert!(cell.get().is_none());
}

#[test]
fn direct_rayon_work_under_a_guard_panics() {
    let lock = Mutex::new(0u64);
    let message = panics(|| {
        Seq::enter(|seq| {
            let mut total = lock.lock(seq);
            *total = (0..1_000_000u64).into_par_iter().sum();
        });
    });
    assert!(message.contains("parallel work started inside a blocking section"), "{message}");
}

#[test]
fn a_guard_allows_parallel_work_again_once_dropped() {
    let lock = Mutex::new(Vec::new());
    Par::enter(|par| {
        for round in 0..3u32 {
            let doubled = par.map(&[1u32, 2, 3], 1, |_, &x| x * 2 + round);
            lock.lock(par.seq()).extend(doubled);
        }
    });
    assert_eq!(lock.lock(&mut Seq::new()).len(), 9);
}
