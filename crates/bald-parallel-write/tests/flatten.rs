use bald_parallel_write::{par_flatten, par_flatten_with_capacity};
use std::sync::atomic::{AtomicUsize, Ordering};

#[test]
fn empty_inputs_and_nonempty_zero_sized_values_keep_their_semantics() {
    for parts in
        [Vec::<Vec<u32>>::new(), vec![Vec::new(), Vec::new()], vec![Vec::with_capacity(8), Vec::with_capacity(16)]]
    {
        let flattened = bald_test_support_par::par(|par| par_flatten(par, parts));
        assert!(flattened.is_empty());
        assert_eq!(flattened.capacity(), 0);
    }
    static DROPS: AtomicUsize = AtomicUsize::new(0);
    struct Marker;
    impl Drop for Marker {
        fn drop(&mut self) {
            DROPS.fetch_add(1, Ordering::Relaxed);
        }
    }
    let values =
        bald_test_support_par::par(|par| par_flatten(par, vec![(0..17).map(|_| Marker).collect(), Vec::new()]));
    assert_eq!(values.len(), 17);
    assert_eq!(DROPS.load(Ordering::Relaxed), 0);
    drop(values);
    assert_eq!(DROPS.load(Ordering::Relaxed), 17);
}

#[test]
fn overflowing_zero_sized_lengths_are_still_rejected() {
    let parts = vec![Vec::from([(); usize::MAX]), vec![()]];
    assert!(std::panic::catch_unwind(|| bald_test_support_par::par(|par| par_flatten(par, parts))).is_err());
}

#[test]
fn a_tail_can_be_appended_without_reallocating_the_prefix() {
    let empty = bald_test_support_par::par(|par| par_flatten_with_capacity::<u32>(par, vec![vec![]], 8));
    assert!(empty.is_empty());
    assert!(empty.capacity() >= 8);
    for capacity in [0, 2, 5, 8] {
        let chunks = vec![vec![1, 2], vec![], vec![3, 4, 5]];
        let mut out = bald_test_support_par::par(|par| par_flatten_with_capacity(par, chunks, capacity));
        assert_eq!(out, [1, 2, 3, 4, 5]);
        assert!(out.capacity() >= capacity);
        let before = out.as_ptr();
        out.extend(6..=capacity);
        assert_eq!(out.as_ptr(), before);
        assert!(out.into_iter().eq(1..=capacity.max(5)));
    }
}
