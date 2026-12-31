use bald_thread_reservoir::{hand_to_pool, run_parts, start, started};
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::time::Duration;

fn main() {
    let serial = AtomicUsize::new(0);
    assert!(!started());
    start(0);
    assert!(!started());
    run_parts(0, 0, &|_| {
        panic!("empty run");
    });
    run_parts(5, 3, &|p| {
        assert_eq!(serial.fetch_add(1, Ordering::Relaxed), p);
    });
    assert_eq!(serial.load(Ordering::Relaxed), 5);
    start(4);
    start(4);
    assert!(started());
    let lending = AtomicBool::new(false);
    let active = AtomicUsize::new(0);
    for round in 0..8 {
        let mask = AtomicUsize::new(0);
        run_parts(32, 3, &|p| {
            if active.fetch_add(1, Ordering::SeqCst) != 0 {
                lending.store(true, Ordering::Relaxed);
            }
            let bit = 1usize << ((p + round) % 32);
            assert_eq!(mask.fetch_or(bit, Ordering::Relaxed) & bit, 0);
            std::thread::sleep(Duration::from_millis(1));
            active.fetch_sub(1, Ordering::SeqCst);
        });
        assert_eq!(mask.load(Ordering::Relaxed), 4294967295);
        assert_eq!(active.load(Ordering::SeqCst), 0);
    }
    assert!(lending.load(Ordering::Relaxed));
    if std::env::args_os().nth(1).is_some() {
        let stopped = std::panic::catch_unwind(|| {
            run_parts(1, 0, &|_| {
                panic!("reservoir panic sentinel");
            })
        })
        .is_err();
        assert!(stopped);
        println!("unwound");
        return;
    }
    let done = Arc::new(AtomicBool::new(false));
    let worker = done.clone();
    let mut job = move || {
        worker.store(true, Ordering::Release);
    };
    let start = std::time::Instant::now();
    loop {
        assert!(start.elapsed() < Duration::from_secs(30));
        match hand_to_pool(Some("worker".to_string()), job) {
            Ok(()) => break,
            Err(unused) => {
                job = unused;
                std::thread::yield_now();
            }
        }
    }
    while !done.load(Ordering::Acquire) {
        assert!(start.elapsed() < Duration::from_secs(30));
        std::thread::yield_now();
    }
    println!("serial=5 concurrent=256 worker=ok");
}
