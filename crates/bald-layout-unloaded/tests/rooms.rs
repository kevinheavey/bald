use bald_address_domains::FileOffset;
use bald_elf_types::SHT_PROGBITS;
use bald_layout_merge_types::OutputSectionId;
use bald_layout_unloaded::{add_room, rooms};
use bald_test_support_output_section::section;

#[test]
fn reversed_or_overlapping_sections_cancel_previously_certified_rooms() {
    let mut sections = [
        section(b".debug_a", 0, SHT_PROGBITS, 8, 1, 0),
        section(b".debug_b", 0, SHT_PROGBITS, 9, 1, 0),
        section(b".other", 0, SHT_PROGBITS, 1, 1, 0),
    ];
    let order = [0, 1, 2].map(OutputSectionId::from_u32);
    let end = add_room(true, false, &mut sections, &order, 0);
    let first = sections[1].offset.get();
    assert_eq!(rooms(&sections, &order, end), [(8, first), (first + 9, end - 1)]);
    assert!(rooms(&sections, &[order[1], order[0], order[2]], end).is_empty());
    for bad in [8, first + 1, u64::MAX] {
        sections[2].offset = FileOffset::new(bad);
        assert!(rooms(&sections, &order, end).is_empty());
    }
    assert_eq!(rooms(&sections, &order[..2], end - 2), [(8, first)]);
}
