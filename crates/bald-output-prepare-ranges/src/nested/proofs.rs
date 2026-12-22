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
