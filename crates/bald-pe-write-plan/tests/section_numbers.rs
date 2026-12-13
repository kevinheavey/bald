use bald_pe_write_plan::{OutSec, section_at_rva};
use std::num::NonZeroU16;

#[test]
fn section_numbers_follow_their_ranges_including_hidden_and_merged_sections() {
    let sections = [8, 4, 4].map(|rva| {
        let mut section = OutSec::unplaced(b".data", 0, 1, 12, false);
        section.rva = rva;
        section
    });
    let parent = |rows: &[OutSec]| section_at_rva(rows, 10).map(|id| id.index());
    let mut sections = sections;
    assert_eq!(parent(&sections), None);
    sections[0].number = NonZeroU16::new(1);
    sections[2].number = NonZeroU16::new(1);
    assert_eq!(parent(&sections), Some(2));
    sections.swap(1, 2);
    assert_eq!(parent(&sections), Some(1));
    sections[2].number = NonZeroU16::new(2);
    assert_eq!(parent(&sections), Some(1));
}
