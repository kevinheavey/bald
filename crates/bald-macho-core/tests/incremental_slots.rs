use bald_incremental_slots::{CodeLevel, IncrementalSlack};
use bald_macho_core::incremental_atom_slot;

#[test]
fn an_atom_slot_never_wraps_below_its_size() {
    let slack = IncrementalSlack { code: CodeLevel::Ladder, frames: 0 };
    let slot = |size| incremental_atom_slot("__DATA", "__bss", 1, size, slack);
    assert_eq!(slot(4096), 4608);
    for size in [u64::MAX, u64::MAX / 9 * 8 + 9, 0xffff_ff00_0000_0004] {
        assert_eq!(slot(size), u64::MAX);
    }
}
