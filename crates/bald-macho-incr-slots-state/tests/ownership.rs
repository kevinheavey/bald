#![cfg(kani)]

use bald_macho_incr_slots_state::local_slots::{LocalSlot, LocalSlots, WIDTH};

fn row(owner: u32, count: u32, start: u64) -> u128 {
    u128::from(owner) | (u128::from(count) << 32) | (u128::from(start) << 64)
}

fn word(bytes: &[u8]) -> u128 {
    u128::from_le_bytes(bytes.try_into().unwrap())
}

#[kani::proof]
#[kani::unwind(3)]
fn push_extends_only_an_adjacent_run_with_count_space() {
    let (owner, count, start): (u32, u32, u64) = kani::any();
    kani::assume(count != 0);
    let old = row(owner, count, start);
    let mut slots = LocalSlots::copy_from(&old.to_le_bytes());
    let slot = LocalSlot { object: kani::any(), slot: kani::any() };
    slots.push(slot);
    let adjacent = u128::from(start) + 8 * u128::from(count) == u128::from(slot.slot);
    if adjacent && slot.object == owner && count != u32::MAX {
        assert_eq!(word(slots.encoded()), row(owner, count + 1, start));
    } else {
        assert_eq!(slots.len(), 2);
        assert_eq!(word(&slots.encoded()[..WIDTH]), old);
        assert_eq!(word(&slots.encoded()[WIDTH..]), row(slot.object, 1, slot.slot));
    }
    kani::cover!(slots.len() == 1 && count > 1, "coalesced multiple slots");
    kani::cover!(adjacent && slot.object == owner && count == u32::MAX, "saturated count starts a new run");
}

// An arbitrary subset of the three rows can survive. Check all bytes
// of each survivor, including its owner, original count and address.
#[kani::proof]
#[kani::unwind(4)]
fn retaining_owners_compacts_runs_in_order() {
    let rows: [[u8; WIDTH]; 3] = kani::any();
    let mut slots = LocalSlots::copy_from(rows.as_flattened());
    let retired: u32 = kani::any();
    slots.retain_owners(|owner| owner != retired);
    let mut kept = slots.encoded().as_chunks::<WIDTH>().0.iter();
    for r in &rows {
        if word(r) as u32 != retired {
            assert_eq!(word(kept.next().unwrap()), word(r));
        }
    }
    assert!(kept.next().is_none());
    kani::cover!(
        slots.len() == 1 && word(&rows[0]) as u32 == retired && word(&rows[1]) as u32 == retired,
        "the last row moves over two retired runs"
    );
}
