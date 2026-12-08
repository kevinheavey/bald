use super::{Occupied, Spans};

fn covers((start, size): (u64, u64), address: u64) -> bool {
    start <= address && u128::from(address) < u128::from(start) + u128::from(size)
}

#[kani::proof]
fn nonempty_inclusive_endpoints_cover_exactly_the_input_bytes() {
    let range: (u64, u64) = kani::any();
    let address = kani::any();
    let occupied = Occupied::new(range.0, range.1);
    assert_eq!(occupied.is_some(), range.1 != 0);
    assert_eq!(occupied.is_some_and(|span| span.first <= address && address <= span.last), covers(range, address));
}

#[kani::proof]
fn compaction_preserves_the_union_and_every_gap() {
    let a: (u64, u64) = kani::any();
    let b: (u64, u64) = kani::any();
    let address = kani::any();
    let (Some(mut left), Some(right)) = (Occupied::new(a.0, a.1), Occupied::new(b.0, b.1)) else { return };
    kani::assume(left.first <= right.first);
    let joined = left.join_if_connected(right);
    assert_eq!(joined, u128::from(b.0) <= u128::from(a.0) + u128::from(a.1));
    let retained = left.first <= address && address <= left.last;
    assert_eq!(retained, covers(a, address) || (joined && covers(b, address)));
}

#[kani::proof]
#[kani::unwind(5)]
fn indexing_three_unsorted_nonempty_sections_matches_a_scan() {
    let ranges: [(u64, u64); 3] = kani::any();
    let address = kani::any();
    let [a, b, c] = ranges.map(|(first, size)| Occupied::new(first, size));
    let (Some(a), Some(b), Some(c)) = (a, b, c) else { return };
    let spans = Spans::from_occupied(vec![a, b, c]);
    assert_eq!(spans.contains(address), ranges.iter().any(|&range| covers(range, address)));
    for pair in spans.0.windows(2) {
        assert!(u128::from(pair[0].last) + 1 < u128::from(pair[1].first));
    }
}

#[kani::proof]
#[kani::unwind(2)]
fn empty_sections_cannot_change_membership_of_a_single_byte() {
    let (left, byte, right, address): (u64, u64, u64, u64) = kani::any();
    let ranges = std::iter::once((left, 0)).chain(std::iter::once((byte, 1))).chain(std::iter::once((right, 0)));
    assert_eq!(Spans::new(ranges).contains(address), address == byte);
}
