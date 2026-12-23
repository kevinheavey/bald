use super::Taken;

fn overlap((start, size): (u64, u64), (at, len): (u64, u64)) -> bool {
    u128::from(start) < u128::from(at) + u128::from(len) && u128::from(at) < u128::from(start) + u128::from(size)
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
