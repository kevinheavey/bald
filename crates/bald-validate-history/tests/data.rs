use bald_validate_elf::Section;
use bald_validate_history::data::{GapError, Slot};

fn section(data: &[u8]) -> Section<'_> {
    Section {
        name: b".data",
        kind: 1,
        flags: 3,
        addr: 0x401100,
        offset: 0x1100,
        size: data.len() as u64,
        align: 8,
        entsize: 0,
        link: 0,
        info: 0,
        data,
    }
}

#[test]
fn only_the_first_identical_slot_can_explain_a_gap() {
    let now = section(b"new\0AB\0tail");
    let old = section(b"old\0AB\0");
    let wrong = section(b"old\0AC\0tail");
    let moved = Section { offset: old.offset + 8, ..old };
    let others = [
        moved,
        Section { name: b".data.extra", ..old },
        Section { addr: old.addr + 8, ..old },
        Section { kind: 8, ..old },
        Section { flags: 2, ..old },
    ];
    assert!(matches!(Slot::find(&now, Some(&others)), Slot::Moved));
    assert!(matches!(Slot::find(&now, Some(&[])), Slot::Moved));
    let prior = [moved, old, wrong];
    let slot = Slot::find(&now, Some(&prior));
    for family in [b".data".as_slice(), b".rodata"] {
        assert!(slot.check(family, now.data, 3..7).is_ok());
        assert!(matches!(slot.check(family, now.data, 3..8), Err(GapError::Unexplained)));
    }
    assert!(matches!(slot.check(b".data.extra", now.data, 3..7), Err(GapError::Unexplained)));
    let reordered = [wrong, old];
    let duplicate = Slot::find(&now, Some(&reordered));
    assert!(matches!(duplicate.check(now.name, now.data, 3..7), Err(GapError::Unexplained)));
}

#[test]
fn a_clear_gap_resets_the_evidence() {
    let now = section(b"\0A\0");
    let none = Slot::find(&now, None);
    assert!(matches!(none.check(now.name, now.data, 0..3), Err(GapError::MissingHistory)));
    assert!(matches!(none.check(b".text", now.data, 0..3), Err(GapError::Unexplained)));
    assert!(none.check(b".text", now.data, 0..1).is_ok());
    let reset = [section(&[0; 3])];
    let slot = Slot::find(&now, Some(&reset));
    assert!(slot.check(now.name, reset[0].data, 0..3).is_ok());
    assert!(matches!(slot.check(now.name, now.data, 0..3), Err(GapError::Unexplained)));
}
