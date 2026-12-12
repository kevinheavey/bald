use super::NestedRanges;

#[kani::proof]
#[kani::unwind(5)]
fn coalescing_preserves_every_owned_byte() {
    let input: [(u64, u64); 3] = kani::any();
    let ranges = NestedRanges::new(input.to_vec());
    assert_eq!(ranges.is_some(), input.iter().all(|&(start, end)| start <= end));
    let Some(ranges) = ranges else { return };
    let byte: u64 = kani::any();
    let owns = |&(a, b): &(u64, u64)| a <= byte && byte < b;
    assert_eq!(ranges.0.iter().any(owns), input.iter().any(owns));
    assert!(ranges.0.iter().all(|&(a, b)| a <= b));
    assert!(ranges.0.windows(2).all(|pair| pair[0].1 < pair[1].0));
}

#[kani::proof]
#[kani::unwind(5)]
fn padding_is_exactly_the_unowned_part_of_the_gap() {
    let input: [(u64, u64); 3] = kani::any();
    let count = usize::from(kani::any::<u8>());
    kani::assume(count <= input.len());
    let mut ranges = NestedRanges(input.to_vec());
    ranges.0.truncate(count);
    kani::assume(ranges.0.iter().all(|&(a, b)| a <= b));
    kani::assume(ranges.0.windows(2).all(|pair| pair[0].1 < pair[1].0));
    let (start, end, byte): (u64, u64, u64) = kani::any();
    kani::assume(start <= end);
    let owned = ranges.0.iter().any(|&(a, b)| a <= byte && byte < b);
    let mut previous = start;
    let mut cleared = false;
    ranges.uncovered(start, end, |(a, b)| {
        assert!(previous <= a && a < b && b <= end);
        previous = b;
        cleared |= a <= byte && byte < b;
    });
    assert_eq!(cleared, start <= byte && byte < end && !owned);
}
