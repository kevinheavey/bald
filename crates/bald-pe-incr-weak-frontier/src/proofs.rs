use super::{Candidate, Policy, initial_choice_with_policy, order, source::Source};

fn candidate() -> Candidate {
    let value = kani::any();
    let source = if kani::any() {
        Source::Absolute(value)
    } else if kani::any() {
        Source::Section { section: kani::any(), offset: value }
    } else {
        Source::Undefined
    };
    Candidate {
        owner: kani::any(),
        symbol: kani::any(),
        target: kani::any(),
        fallback: kani::any(),
        public: kani::any(),
        source,
    }
}

#[kani::proof]
#[kani::unwind(9)]
fn stored_coordinate_preserves_candidate_identity() {
    let c = candidate();
    assert_eq!(Candidate::decode(&c.encode()), Some(c));
}

// For a replacement the old entry is overwritten in both indexes, for
// deletion it disappears from both. This is independent of the other keys.
#[kani::proof]
fn an_edit_updates_both_minimum_indexes() {
    let policy = policy();
    let at = order(kani::any(), kani::any());
    let c = if kani::any() { Some(candidate()) } else { None };
    let (key, include) = policy.index_entry(at, c.as_ref());
    assert_eq!(key, if policy == Policy::Last { !at } else { at });
    assert_eq!(policy.key(key), at);
    assert_eq!(include, c.is_some_and(|c| c.source != Source::Absolute(0)));
    kani::cover!(c.is_none() && !include, "deleting a candidate clears its nonzero entry");
    kani::cover!(
        include && c.is_some_and(|c| matches!(c.source, Source::Section { offset: 0, .. })),
        "a section at offset zero remains eligible"
    );
}

fn policy() -> Policy {
    if kani::any() {
        Policy::PreferNonzero
    } else if kani::any() {
        Policy::Last
    } else {
        Policy::First
    }
}

fn row(owner: u32) -> Candidate {
    Candidate {
        owner,
        symbol: 0,
        target: 0,
        fallback: u128::from(owner),
        public: kani::any(),
        source: Source::Absolute(u32::from(kani::any::<bool>())),
    }
}

// Model authenticated storage by its ordered keys. After erasing any old
// value at the edited coordinate, two other candidates remain. Their source
// order differs from the order of rows given to the cold chooser.
#[kani::proof]
#[kani::unwind(4)]
fn incremental_election_matches_fresh_after_insert_replace_or_erase() {
    let policy = policy();
    let left = (order(0, 1), row(1));
    let right = (order(1, 0), row(2));
    let edit = (order(kani::any(), kani::any()), row(3));
    kani::assume(edit.0 != left.0 && edit.0 != right.0);
    let present: bool = kani::any();
    let mut first = if policy == Policy::Last { right } else { left };
    first.0 = if policy == Policy::Last { !first.0 } else { first.0 };
    let mut nonzero = if left.1.source != Source::Absolute(0) {
        Some(left)
    } else if right.1.source != Source::Absolute(0) {
        Some(right)
    } else {
        None
    };
    let (at, include) = policy.index_entry(edit.0, present.then_some(&edit.1));
    if present && at < first.0 {
        first = (at, edit.1);
    }
    if include && nonzero.is_none_or(|next| at < next.0) {
        nonzero = Some((at, edit.1));
    }
    let strong_key: u128 = kani::any();
    let known: bool = kani::any();
    let strong = |key| known.then_some(key == strong_key);
    let rows = [right, left, edit];
    let rows = &rows[..if present { 3 } else { 2 }];
    let fast =
        policy.choose(Some(first), || Some(nonzero), |k| Some(rows.iter().find(|r| r.0 == k).map(|r| r.1)), strong);
    assert_eq!(fast, initial_choice_with_policy(rows, policy, strong));
    kani::cover!(policy == Policy::Last && fast == Some(Some(edit)), "inserted candidate wins last");
    kani::cover!(
        !present && policy == Policy::PreferNonzero && fast == Some(Some(right)),
        "removal exposes the nonzero fallback"
    );
    kani::cover!(fast.is_none(), "a missing strength answer declines the election");
}
