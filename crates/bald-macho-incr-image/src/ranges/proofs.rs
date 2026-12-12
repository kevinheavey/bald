use super::Ranges;

// One arbitrary address witnesses either an omission or an extra byte.
// Check the output shape too, so a byte cannot be returned twice.
#[kani::proof]
#[kani::unwind(5)]
fn gaps_are_exactly_the_uncovered_bytes() {
    let input: [(u64, u64); 3] = kani::any();
    let (lo, hi, x): (u64, u64, u64) = kani::any();
    let covered = input.iter().any(|&(a, b)| a <= x && x < b);
    // Assume only the contract of the standard filter and sort.
    kani::assume(input[0].0 <= input[1].0 && input[1].0 <= input[2].0);
    for (a, b) in input {
        kani::assume(a < b);
    }
    let ranges = Ranges::from_sorted(input.to_vec());
    assert_eq!(ranges.contains(x), covered);
    let mut cursor = lo;
    let mut found = false;
    for (a, b) in ranges.gaps(lo, hi) {
        assert!(cursor <= a && a < b && b <= hi);
        found |= a <= x && x < b;
        cursor = b;
    }
    assert_eq!(found, lo <= x && x < hi && !covered);
    kani::cover!(
        found && input[0].0 < input[1].0 && input[1].0 < input[0].1 && input[0].1 < input[1].1 && x == input[1].1,
        "gap after overlapping writes"
    );
}
