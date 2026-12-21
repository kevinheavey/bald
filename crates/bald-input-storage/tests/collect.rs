use bald_input_storage::par_collect_ok;
use rayon::prelude::*;

#[test]
fn values_with_destructors_unwrap_in_order() {
    let out = bald_test_support_par::par(|par| par_collect_ok(par, par.into_iter(0..50_000).map(|i| Ok(vec![i; 3]))))
        .unwrap();
    assert!(out.iter().enumerate().all(|(i, value)| *value == vec![i; 3]));
}

#[test]
fn the_first_error_by_position_is_returned() {
    let error = bald_test_support_par::par(|par| {
        let results = par
            .into_iter(0..50_000)
            .map(|i| if i % 7_000 == 6_999 { Err(anyhow::anyhow!("error {i}")) } else { Ok(vec![i]) });
        par_collect_ok(par, results).unwrap_err()
    });
    assert_eq!(error.to_string(), "error 6999");
}

#[test]
fn parallel_error_keeps_index_order_and_drops_every_owned_value_once() {
    use std::sync::Arc;
    use std::sync::atomic::{AtomicUsize, Ordering};

    #[derive(Debug)]
    struct ValueDrop(Arc<AtomicUsize>);
    impl Drop for ValueDrop {
        fn drop(&mut self) {
            self.0.fetch_add(1, Ordering::Relaxed);
        }
    }
    let drops = Arc::new(AtomicUsize::new(0));
    let visits = AtomicUsize::new(0);
    let error = bald_test_support_par::par(|par| {
        let results = par.into_iter(0..5).map(|i| {
            visits.fetch_add(1, Ordering::Relaxed);
            if i == 2 || i == 4 {
                anyhow::bail!("error {i}");
            }
            Ok(ValueDrop(drops.clone()))
        });
        par_collect_ok(par, results)
    })
    .unwrap_err();
    assert_eq!(error.to_string(), "error 2");
    assert_eq!(visits.load(Ordering::Relaxed), 5);
    assert_eq!(drops.load(Ordering::Relaxed), 3);
}
