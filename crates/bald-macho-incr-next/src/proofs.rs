use bald_macho_incr_slots_state::selector_refs::{Runs, SelectorRefs, WIDTH};

fn singleton(stub: u64) -> [u8; WIDTH] {
    let mut row = [0; WIDTH];
    row[..8].copy_from_slice(&stub.to_le_bytes());
    row[8] = 1;
    row
}

// Project the delta map onto an arbitrary selector. Objects may share
// a selector, including when a removed object's use moves to a new one.
#[kani::proof]
#[kani::stub(super::same_selectors, same_row)]
#[kani::unwind(4)]
fn selector_delta_matches_recount_after_change_addition_and_removal() {
    let (removed, old, changed, added, stub): (u64, u64, u64, u64, u64) = kani::any();
    let before = [singleton(removed), singleton(old)];
    let mut delta = 0;
    let mut edits = 0;
    super::selector_edits(
        [Some(1), None].into_iter(),
        &[0],
        |i| Runs::parse(&before[i]).unwrap(),
        |i| SelectorRefs::copy_from(Runs::parse(&singleton([changed, added][i])).unwrap()),
        |key, change| {
            edits += 1;
            if key == stub {
                delta += change;
            }
        },
    );
    let uses = |a, b| i64::from(a == stub) + i64::from(b == stub);
    assert_eq!(uses(removed, old) + delta, uses(changed, added));
    assert_eq!(edits, if old == changed { 2 } else { 4 });
    kani::cover!(delta == -2, "two owners vanish");
    kani::cover!(delta == 0 && removed == stub && added == stub, "transferred reference cancels");
}

// Equivalent equality on one full row, without unrolling libc memcmp.
#[allow(dead_code, reason = "called through kani::stub")]
fn same_row(a: &[u8], b: &[u8]) -> bool {
    u128::from_le_bytes(a.try_into().unwrap()) == u128::from_le_bytes(b.try_into().unwrap())
}
