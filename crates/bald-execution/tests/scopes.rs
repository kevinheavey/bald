use bald_execution::{Scope, build, embedded, install, limit, maximum};
use bald_par::{Condvar, Mutex};
use bald_test_support_par::{broadcast, install as install_on};
use rayon::prelude::*;
use std::num::NonZeroUsize;
use std::sync::Arc;

#[test]
fn workers_inherit_their_call_budget_and_nested_pools_restore_the_host() {
    let host = rayon::ThreadPoolBuilder::new().num_threads(3).build().unwrap();
    install_on(&host, |_| {
        let before = rayon::current_thread_index();
        {
            let _scope = Scope::enter(NonZeroUsize::new(2)).unwrap();
            install(|_| {
                assert!(embedded());
                assert_eq!(bald_execution::threads::width(), 1);
                let pool = build(rayon::ThreadPoolBuilder::new().num_threads(16)).unwrap();
                assert_eq!(pool.current_num_threads(), 2);
                install_on(&pool, |par| {
                    par.into_iter(0..100).for_each(|_| {
                        assert_eq!(limit(99), 2);
                        assert_eq!(rayon::current_num_threads(), 2);
                    })
                });
            })
            .unwrap();
        }
        assert!(!embedded());
        assert_eq!(rayon::current_thread_index(), before);
        assert_eq!(rayon::current_num_threads(), 3);
    });
}

#[test]
fn concurrent_scopes_have_independent_limits() {
    // Both scopes are entered before either builds its pool.
    let ready = Arc::new((Mutex::new(0usize), Condvar::new()));
    std::thread::scope(|threads| {
        for count in [1, 4] {
            let ready = ready.clone();
            threads.spawn(move || {
                let _scope = Scope::enter(NonZeroUsize::new(count)).unwrap();
                let (arrived, all_arrived) = &*ready;
                arrived.with(|arrived| *arrived += 1);
                all_arrived.notify_all();
                all_arrived.wait_while(arrived, |arrived| *arrived < 2, |_| ());
                let pool = build(rayon::ThreadPoolBuilder::new().num_threads(12)).unwrap();
                broadcast(&pool, |_, _| assert_eq!(maximum().unwrap().get(), count));
                assert_eq!(pool.current_num_threads(), count);
            });
        }
    });
    assert!(!embedded());
}

#[test]
fn unwinding_restores_the_callers_policy() {
    let result = std::panic::catch_unwind(|| {
        let _scope = Scope::enter(NonZeroUsize::new(2)).unwrap();
        install(|_| panic!("failed link")).unwrap();
    });
    assert!(result.is_err());
    assert!(!embedded());
}

#[test]
fn sidecar_jobs_keep_the_callers_budget_and_report_unjoined_panics() {
    let _scope = Scope::enter(NonZeroUsize::new(2)).unwrap();
    install(|_| {
        bald_execution::threads::scope(|threads| {
            let job = threads.spawn(|| {
                assert!(embedded());
                assert_eq!(maximum().unwrap().get(), 2);
                assert!(rayon::current_num_threads() <= 2);
                17
            });
            assert_eq!(job.join().unwrap(), 17);
        });
        assert!(
            std::panic::catch_unwind(|| {
                bald_execution::threads::scope(|threads| {
                    threads.spawn(|| panic!("sidecar failed"));
                });
            })
            .is_err()
        );
    })
    .unwrap();
}

#[test]
fn generations_distinguish_calls_and_restore_nested_scopes() {
    assert_eq!(bald_execution::generation(), None);
    let outer = Scope::enter(None).unwrap();
    let first = bald_execution::generation().unwrap();
    let inner = Scope::enter(None).unwrap();
    assert_ne!(bald_execution::generation(), Some(first));
    drop(inner);
    assert_eq!(bald_execution::generation(), Some(first));
    drop(outer);
    let next = Scope::enter(None).unwrap();
    assert_ne!(bald_execution::generation(), Some(first));
    drop(next);
    assert_eq!(bald_execution::generation(), None);
}

#[cfg(target_os = "linux")]
#[test]
fn the_creation_mask_is_scoped_to_the_embedded_call() {
    let Some(mask) = bald_execution::linux_umask() else { return };
    assert!(mask <= 0o777);
    assert_eq!(bald_execution::mask(), None);
    {
        let _scope = Scope::enter(None).unwrap();
        assert_eq!(bald_execution::mask(), Some(mask));
        install(|_| {
            assert_eq!(bald_execution::mask(), Some(mask));
        })
        .unwrap();
    }
    assert_eq!(bald_execution::mask(), None);
}
