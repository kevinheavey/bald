#![cfg(kani)]

use bald_performance_policy::estimate::PRODUCTION;

#[kani::proof]
fn skipping_impossible_dynamic_input_counts_preserves_worker_policy() {
    let (inputs, direct, libraries, bytes): (usize, usize, usize, u64) = kani::any();
    kani::assume(direct <= inputs && libraries <= inputs - direct);
    let original = PRODUCTION.small_dynamic_input_counts(inputs, direct, libraries)
        && PRODUCTION.small_dynamic_direct_bytes(bytes);
    assert_eq!(original, PRODUCTION.may_be_small_dynamic(inputs) && original);
    kani::cover!(original && inputs == 10, "smallest production dynamic link still qualifies");
    kani::cover!(inputs > 1200 && !PRODUCTION.may_be_small_dynamic(inputs), "large command skips the name scan");
}
