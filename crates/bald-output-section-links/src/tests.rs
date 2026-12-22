use super::{LinkOrderTarget, OutputRelocationSection, OutputSectionId, SectionNumbering, index_section_links};

#[test]
fn section_links_follow_header_order_and_preserve_missing_targets() {
    let section = OutputSectionId::from_u32;
    let order = [section(3), section(0), section(2), section(3), section(5), section(1)];
    let relocation =
        |from, to| OutputRelocationSection { section: section(from), target: section(to), entries: Vec::new().into() };
    let ordered = |from, to| LinkOrderTarget { section: section(from), target: section(to) };
    let links = index_section_links(
        7,
        &order,
        SectionNumbering::new(order.len()).unwrap(),
        &[relocation(0, 5), relocation(2, 3), relocation(0, 2), relocation(4, 99), relocation(99, 0)],
        &[ordered(0, 1), ordered(0, 5), ordered(5, 6), ordered(99, 0)],
    );
    // Relocation records keep their last association; link-order records
    // keep their first. Both use header positions rather than output IDs.
    assert_eq!(links[0].relocation_target, Some(3));
    assert_eq!(links[0].order_target, Some(6));
    assert_eq!(links[2].relocation_target, Some(1));
    assert_eq!(links[2].order_target, None);
    // An absent target still has a relationship with index zero; it must
    // not turn into a section without the relocation/link-order metadata.
    assert_eq!(links[4].relocation_target, Some(0));
    assert_eq!(links[5].order_target, Some(0));
    assert_eq!(links[1].relocation_target, None);
    assert_eq!(links[1].order_target, None);
}

#[test]
fn ordinary_sections_need_no_link_index() {
    assert!(
        index_section_links(1, &[OutputSectionId::from_u32(0)], SectionNumbering::new(1).unwrap(), &[], &[]).is_empty()
    );
}
