use bald_layout_merge_types::OutputSectionId;
use bald_layout_script_empty::pass::PassIndex;

#[test]
fn a_section_is_asked_about_once() {
    let index = PassIndex::default();
    for (section, answer) in [(3, true), (0, false), (7, false), (1, true)] {
        assert_eq!(index.stripped(section, || answer), answer);
        assert_eq!(index.stripped(section, || unreachable!()), answer);
    }
}

#[test]
fn described_sections_come_before_in_the_output_order() {
    let id = OutputSectionId::from_usize_unchecked;
    for described in 0..1_u32 << 6 {
        let index = PassIndex::default();
        // Section 2 has no place in the order.
        let order = [4, 0, 5, 1, 3].map(id);
        let is_described = |section: OutputSectionId| described >> section.index() & 1 != 0;
        for section in 0..8 {
            let at = order.iter().position(|other| other.index() == section).unwrap_or(0);
            let expected = order[..at].iter().copied().rfind(|&other| is_described(other));
            assert_eq!(index.described_before(section, &order, is_described), expected);
        }
    }
}
