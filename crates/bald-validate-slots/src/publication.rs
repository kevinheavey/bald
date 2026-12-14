//! A four-byte initialized section at a fixed file and virtual address.
//! The two live contributions grow inward from either end. As in the
//! placement checker, their live bytes are checked separately. This proof
//! covers the gap between them and the commit of the new evidence.
use super::publish;
use bald_validate_history::data::Slot;

#[derive(Default, Clone, Copy, PartialEq, Eq)]
struct Generation {
    bytes: [u8; 4],
    left_end: usize,
    right_start: usize,
    epoch: u8,
}

fn edit(
    state: &mut Generation,
    left_end: usize,
    right_start: usize,
    epoch: u8,
    reset: bool,
    late_failure: bool,
) -> bool {
    let before = *state;
    let bytes: [u8; 4] = kani::any();
    let candidate = Generation { bytes, left_end, right_start, epoch };
    let accepted = publish(
        state,
        |initial, patch: &mut Generation, fresh| {
            let slot = if reset {
                *fresh = Some(candidate);
                Slot::NoHistory
            } else {
                *patch = candidate;
                Slot::Same(&initial.bytes)
            };
            slot.check(b".data", &bytes, left_end..right_start).map_err(|_| ())?;
            if late_failure { Err(()) } else { Ok(()) }
        },
        |current, patch| *current = patch,
    )
    .is_ok();

    // Compare against a bytewise ownership oracle. An inactive run has
    // just one origin, even when individual zero bytes match both origins.
    let mut disjoint = true;
    let mut inherited = !reset;
    let mut cleared = true;
    for i in 0..4 {
        let left = i < left_end;
        let right = i >= right_start;
        disjoint &= !(left && right);
        if !left && !right {
            inherited &= bytes[i] == before.bytes[i];
            cleared &= bytes[i] == 0;
        }
    }
    assert!(accepted == (disjoint && (inherited || cleared) && !late_failure));
    assert!(*state == if accepted { candidate } else { before });
    accepted
}

#[kani::proof]
#[kani::unwind(8)]
fn retirement_reuse_and_regrowth_commit_only_on_success() {
    let mut live = Generation { bytes: kani::any(), left_end: 4, right_start: 4, epoch: 0 };
    let old = live.bytes;
    let retired = edit(&mut live, 0, 4, 1, kani::any(), kani::any());
    let cleared = live.bytes == [0; 4];
    let reused = edit(&mut live, 1, 3, 2, kani::any(), kani::any());
    let middle = live.bytes;
    let (left, right): (usize, usize) = kani::any();
    kani::assume(left <= 4 && right <= 4);
    let (reset, late_failure) = kani::any();
    let grown = edit(&mut live, left, right, 3, reset, late_failure);
    kani::cover!(reset && !late_failure && grown, "new baseline");
    kani::cover!(reset && late_failure && left == right && live.epoch == 2, "late failure after a complete reset");
    kani::cover!(!reset && late_failure && left == right && live.epoch == 2, "late failure after a complete patch");
    kani::cover!(
        retired && reused && grown && left == 3 && right == 3 && old[1] != 0 && middle[1] == old[1],
        "retire, reuse and regrow"
    );
    kani::cover!(retired && cleared && old[1] != 0 && !reused && grown, "recovery after a failed reuse");
    kani::cover!(retired && reused && left > right && !grown && live.epoch == 2, "overlap preserves the accepted edit");
}
