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
