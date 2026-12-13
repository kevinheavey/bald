#![cfg(kani)]

use bald_macho_incr_slots_state::selector_refs::{Runs, SelectorRefs};

// Compute the three order statistics independently of sort and dedup.
// The median survives only when it differs from both endpoints.
#[kani::proof]
#[kani::unwind(4)]
fn selector_runs_recover_exactly_the_sorted_unique_addresses() {
    let input @ [a, b, c]: [u64; 3] = kani::any();
    let lo = a.min(b).min(c);
    let mid = c.clamp(a.min(b), a.max(b));
    let hi = a.max(b).max(c);
    let encoded = SelectorRefs::from_values(input.into_iter());
    assert!(Runs::parse(encoded.encoded()).is_some());
    let mut values = encoded.values();
    assert_eq!(values.next(), Some(lo));
    if lo < mid && mid < hi {
        assert_eq!(values.next(), Some(mid));
    }
    if lo != hi {
        assert_eq!(values.next(), Some(hi));
    }
    assert!(values.next().is_none());
    kani::cover!(encoded.len() == 3, "both gaps exceed a u32 stride");
    kani::cover!(encoded.len() == 1 && input[0] > input[1] && input[1] > input[2], "one descending progression");
    kani::cover!(input[0] == input[2] && input[1] == u64::MAX, "duplicate and maximum address");
}
