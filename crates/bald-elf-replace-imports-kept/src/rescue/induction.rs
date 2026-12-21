//! Induct over reverse edges, assuming the decoded caller relations,
//! recorded chain verdict and first-visit predicate. A pending caller
//! carries a path to the queried section. The empty path is the seed.
//! Each step either closes the path, extends it by the supplied edge,
//! skips an already encountered pair, or declines on the visit limit.
use super::{Frontier, Section};

fn section() -> Section<'static> {
    (if kani::any() { "a" } else { "b" }, kani::any(), kani::any())
}

#[kani::proof]
#[kani::unwind(3)]
fn rescue_starts_at_the_requested_section_and_counts_only_new_visits() {
    let target = section();
    let mut search = Frontier::new(target);
    assert!(search.remaining == 256 && search.pending.as_slice() == [target]);
    // After 'seen' expansions, any owner/index pair can be on top.
    // This last pending obligation can already have been encountered.
    let seen: u16 = kani::any();
    kani::assume(seen <= 256);
    search.remaining = 256 - seen;
    let fresh = kani::any();
    let next = search.next(&mut |owner, at| {
        assert!(owner == target.1 && at == target.2);
        fresh
    });
    assert!(next.is_err() == (fresh && seen == 256));
    let next = next.ok().flatten();
    let expand = fresh && seen < 256;
    assert!(next == expand.then_some(target));
    assert!(search.remaining == 256 - seen - u16::from(expand));
    assert!(search.pending.is_empty());
    // An already visited pair also preserves the next obligation.
    // A search that stopped at the duplicate would lose that caller.
    let older = section();
    kani::assume((older.1, older.2) != (target.1, target.2));
    let mut search = Frontier::new(older);
    search.remaining = 256 - seen;
    search.pending.push(target);
    let next = search.next(&mut |owner, at| (owner, at) != (target.1, target.2));
    assert!(next.is_err() == (seen == 256));
    let next = next.ok().flatten();
    assert!(next == (seen < 256).then_some(older));
    assert!(search.remaining == 256 - seen - u16::from(next.is_some()));
    assert!(search.pending.is_empty());
    kani::cover!(seen == 0 && expand, "seed");
    kani::cover!(seen == 255 && expand, "last admissible section");
    kani::cover!(seen == 256 && fresh, "refuse the next new section");
    kani::cover!(!fresh && seen == 255 && next.is_some(), "duplicate leaves the last visit available");
}

// The rest of the pending stack is a frame: follow uses only Vec::push,
// and the successful pop of a new section removes just the top. Keep
// one arbitrary older obligation to check it survives either outcome.
#[kani::proof]
#[kani::unwind(3)]
fn every_caller_closes_the_path_or_preserves_its_exact_next_section() {
    let older = section();
    let caller = section();
    let seen: u16 = kani::any();
    kani::assume(seen > 0 && seen <= 256);
    let mut pending = Vec::with_capacity(2);
    pending.push(older);
    let mut search = Frontier { pending, remaining: 256 - seen };
    let rooted: bool = kani::any();
    let held = search.follow(caller, &|owner, at| {
        assert!(owner == caller.1 && at == caller.2);
        rooted
    });
    assert!(held == rooted);
    assert!(search.remaining == 256 - seen);
    if !held {
        assert!(search.pending.len() == 2 && search.pending[1] == caller);
        let next = search.next(&mut |_, _| true);
        assert!(next.is_err() == (seen == 256));
        let next = next.ok().flatten();
        assert!(next == (seen < 256).then_some(caller));
        assert!(search.remaining == 256 - seen - u16::from(next.is_some()));
    }
    assert!(search.pending.as_slice() == [older]);
    kani::cover!(held && seen == 256, "root on last allowed expansion");
    kani::cover!(!held && seen == 256, "another expansion would exceed budget");
    kani::cover!(!held && seen < 256 && older.1 != caller.1 && older.2 == caller.2, "same index in another object");
    kani::cover!(
        !held && seen < 256 && older.1 == caller.1 && older.2 != caller.2,
        "another section of the same object"
    );
}
