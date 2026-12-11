use bald_input_storage::par_collect_ok;
use rayon::prelude::*;

#[test]
fn values_with_destructors_unwrap_in_order() {
    let out = par_collect_ok((0..50_000).into_par_iter().map(|i| Ok(vec![i; 3]))).unwrap();
    assert!(out.iter().enumerate().all(|(i, value)| *value == vec![i; 3]));
}

#[test]
fn the_first_error_by_position_is_returned() {
    let results = (0..50_000)
        .into_par_iter()
        .map(|i| if i % 7_000 == 6_999 { Err(anyhow::anyhow!("error {i}")) } else { Ok(vec![i]) });
    assert_eq!(par_collect_ok(results).unwrap_err().to_string(), "error 6999");
}
