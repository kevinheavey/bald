use super::subtract_sorted;

#[kani::proof]
#[kani::unwind(5)]
fn only_writer_owned_bytes_are_removed_from_clearing() {
    let clear: [(u64, u64); 3] = kani::any();
    let covered: [(u64, u64); 3] = kani::any();
    let (n, m): (u8, u8) = kani::any();
    kani::assume(n <= 3 && m <= 3);
    let clear = &clear[..usize::from(n)];
    let covered = &covered[..usize::from(m)];
    kani::assume(clear.iter().all(|&(a, b)| a <= b));
    kani::assume(covered.iter().all(|&(a, b)| a <= b));
    kani::assume(clear.windows(2).all(|p| p[0].1 <= p[1].0));
    // Retained writers can overlap or enclose one another.
    kani::assume(covered.windows(2).all(|p| p[0].0 <= p[1].0));

    let byte: u64 = kani::any();
    let owns = |&(a, b): &(u64, u64)| a <= byte && byte < b;
    let mut previous = 0;
    let mut cleared = false;
    subtract_sorted(clear.iter().copied(), covered, |(a, b)| {
        assert!(previous <= a && a < b);
        previous = b;
        cleared |= a <= byte && byte < b;
    });
    assert_eq!(cleared, clear.iter().any(owns) && !covered.iter().any(owns));
}
