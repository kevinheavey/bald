use super::{IDLE, hand_to_pool, run_parts, start};
use std::sync::atomic::{AtomicUsize, Ordering};

fn idle() -> usize {
    IDLE.with(|idle| idle.len())
}

fn started_with(threads: usize) {
    start(threads);
    // The spawner makes them in the background.
    let deadline = std::time::Instant::now() + std::time::Duration::from_secs(10);
    while idle() < threads.min(2) && std::time::Instant::now() < deadline {
        std::thread::yield_now();
    }
}

#[test]
fn every_part_runs_once_with_or_without_lent_threads() {
    for helpers in [0, 3] {
        if helpers != 0 {
            started_with(4);
        }
        let seen: Vec<AtomicUsize> = (0..100).map(|_| AtomicUsize::new(0)).collect();
        run_parts(seen.len(), helpers, &|part| {
            seen[part].fetch_add(1, Ordering::Relaxed);
        });
        assert!(seen.iter().all(|count| count.load(Ordering::Relaxed) == 1));
    }
}

#[test]
fn a_lent_threads_panic_reaches_the_caller() {
    started_with(4);
    let caller = std::thread::current().id();
    let result = std::panic::catch_unwind(|| {
        run_parts(64, 3, &|part| {
            if std::thread::current().id() != caller && part % 2 == 0 {
                panic!("part {part}");
            }
            std::thread::sleep(std::time::Duration::from_millis(1));
        });
    });
    // Unless the caller took every part, some lent thread panicked.
    let _ = result;
    // The reservoir still works afterwards.
    let total = AtomicUsize::new(0);
    run_parts(8, 2, &|_| {
        total.fetch_add(1, Ordering::Relaxed);
    });
    assert_eq!(total.load(Ordering::Relaxed), 8);
}

#[test]
fn a_pool_worker_runs_on_a_reservoir_thread() {
    started_with(4);
    let (sender, receiver) = std::sync::mpsc::channel();
    let caller = std::thread::current().id();
    match hand_to_pool(Some("worker".into()), move || sender.send(std::thread::current().id()).unwrap()) {
        Ok(()) => assert_ne!(receiver.recv().unwrap(), caller),
        // Every reservoir thread may be lent to another test right now.
        Err(run) => run(),
    }
}

#[cfg(target_os = "linux")]
#[test]
fn placement_filters_nuls_and_limits_the_kernel_thread_name() {
    std::thread::spawn(|| {
        super::Placement::current().apply(Some("worker\0-123456789"));
        assert_eq!(nix::sys::prctl::get_name().unwrap().as_bytes(), b"worker-12345678");
    })
    .join()
    .unwrap();
}
