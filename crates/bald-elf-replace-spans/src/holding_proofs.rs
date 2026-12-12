use super::{holding, holds_from, last_eligible};

fn owns((at, len): (u64, u64), (start, size): (u64, u64)) -> bool {
    at <= start && u128::from(start) + u128::from(size) <= u128::from(at) + u128::from(len)
}

#[kani::proof]
fn the_offset_test_is_exact_for_every_eligible_owner() {
    let owner: (u64, u64) = kani::any();
    let query: (u64, u64) = kani::any();
    kani::assume(owner.0 <= query.0);
    assert_eq!(holds_from(owner, query.0, query.1), owns(owner, query));
}

#[kani::proof]
fn removing_a_contained_owner_preserves_every_query() {
    let (earlier, later, query): ((u64, u64), (u64, u64), (u64, u64)) = kani::any();
    kani::assume(earlier.0 <= later.0 && holds_from(earlier, later.0, later.1));
    assert!(!owns(later, query) || owns(earlier, query));
}

#[kani::proof]
fn the_last_eligible_retained_owner_decides_containment() {
    let (earlier, later, query): ((u64, u64), (u64, u64), (u64, u64)) = kani::any();
    kani::assume(earlier.0 <= later.0 && later.0 <= query.0);
    kani::assume(!holds_from(earlier, later.0, later.1));
    assert_eq!(holds_from(later, query.0, query.1), owns(earlier, query) || owns(later, query));
}

// The offset proof verifies this replacement for every eligible owner.
// Assert eligibility at each call made by the real sorting and search code.
#[allow(dead_code, reason = "called through kani::stub")]
fn eligible_owner_contains(owner: (u64, u64), start: u64, size: u64) -> bool {
    assert!(owner.0 <= start);
    owns(owner, (start, size))
}

#[kani::proof]
#[kani::unwind(5)]
#[kani::stub(super::holds_from, eligible_owner_contains)]
fn three_unsorted_owners_match_an_exhaustive_search() {
    let ranges: [(u64, u64); 3] = kani::any();
    let query: (u64, u64) = kani::any();
    let indexed = holding(ranges.into_iter());
    assert_eq!(indexed(query.0, query.1), ranges.iter().any(|&r| owns(r, query)));
}

#[kani::proof]
#[kani::unwind(6)]
fn search_returns_the_last_match_for_every_partition_through_32_owners() {
    let len = usize::from(kani::any::<u8>());
    let eligible = usize::from(kani::any::<u8>());
    kani::assume(eligible <= len && len <= 32);
    // On sorted starts, the binary search sees precisely a matching prefix.
    // Use the index as the owner identity so only the search loop needs
    // unwinding. Five halvings suffice for every length through 32.
    const OWNERS: [usize; 32] = {
        let mut ids = [0; 32];
        let mut i = 0;
        while i < ids.len() {
            ids[i] = i;
            i += 1;
        }
        ids
    };
    let found = last_eligible(&OWNERS[..len], |&id| id < eligible);
    assert_eq!(found.copied(), eligible.checked_sub(1));
}
