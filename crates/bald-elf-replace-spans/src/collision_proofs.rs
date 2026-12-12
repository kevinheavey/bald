use super::{Occupied, Taken, before_end};

fn overlap((start, size): (u64, u64), (at, len): (u64, u64)) -> bool {
    u128::from(start) < u128::from(at) + u128::from(len) && u128::from(at) < u128::from(start) + u128::from(size)
}

#[kani::proof]
fn search_bound_is_exact_for_every_address() {
    let (start, size, address): (u64, u64, u64) = kani::any();
    assert_eq!(before_end(start, size)(address), u128::from(address) < u128::from(start) + u128::from(size));
}

fn check_insertion(stored: (u64, u64)) {
    let query: (u64, u64) = kani::any();
    let mut taken = Taken::default();
    taken.push(stored);
    assert_eq!(taken.meets(query.0, query.1), overlap(query, stored));
}

// Points and occupied spans use separate trees. Keep the unused tree
// empty on each path, including the empty query and wrapping-end cases.
#[kani::proof]
#[kani::unwind(2)]
fn a_single_point_answers_every_overlap_query() {
    check_insertion((kani::any(), 0));
}

#[kani::proof]
#[kani::unwind(2)]
fn a_single_span_answers_every_overlap_query() {
    let size: u64 = kani::any();
    kani::assume(size != 0);
    check_insertion((kani::any(), size));
}

#[kani::proof]
fn merging_overlapping_spans_preserves_every_query() {
    let a: (u64, u64) = kani::any();
    let b: (u64, u64) = kani::any();
    let query: (u64, u64) = kani::any();
    let (Some(left), Some(right)) = (Occupied::new(a.0, a.1), Occupied::new(b.0, b.1)) else { return };
    kani::assume(left.first <= right.last && right.first <= left.last);
    let union = left.union(right);
    let hits = before_end(query.0, query.1)(union.first) && query.0 <= union.last;
    assert_eq!(hits, overlap(query, a) || overlap(query, b));
}

#[kani::proof]
fn the_first_eligible_span_decides_overlap_for_disjoint_successors() {
    let a: (u64, u64) = kani::any();
    let b: (u64, u64) = kani::any();
    let query: (u64, u64) = kani::any();
    let (Some(left), Some(right)) = (Occupied::new(a.0, a.1), Occupied::new(b.0, b.1)) else { return };
    kani::assume(left.last < right.first);
    kani::assume(query.0 <= left.last);
    assert_eq!(before_end(query.0, query.1)(left.first), overlap(query, a) || overlap(query, b));
}

#[kani::proof]
fn the_first_point_after_start_decides_overlap_for_later_points() {
    let (start, size, first, later): (u64, u64, u64, u64) = kani::any();
    kani::assume(start < first && first < later);
    let hits = size > 1 && first - start < size;
    assert_eq!(hits, overlap((start, size), (first, 0)) || overlap((start, size), (later, 0)));
}

/// A valid sorted prefix is summarized by its farthest occupied byte and owner.
#[kani::proof]
fn ownership_sweep_preserves_every_future_conflict() {
    let previous: Option<(usize, u64)> = kani::any();
    let (first, last, owner): (u64, u64, usize) = kani::any();
    kani::assume(first <= last);
    let mut active = previous;
    let conflict = super::owner_conflict(&mut active, first, last, owner);
    assert_eq!(conflict, previous.is_some_and(|(other, end)| other != owner && first <= end));
    if !conflict {
        let (future, next): (u64, usize) = kani::any();
        kani::assume(future >= first);
        let hits = |span: (usize, u64)| span.0 != next && future <= span.1;
        assert_eq!(active.is_some_and(hits), previous.is_some_and(hits) || hits((owner, last)));
    }
    kani::cover!(conflict && first == last, "single shared byte keeps ownership guard");
    kani::cover!(
        !conflict && previous.is_some_and(|(o, end)| o != owner && end < first),
        "disjoint owners release guard"
    );
}
