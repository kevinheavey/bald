use bald_pe_write_plan::{OutSec, section_at_rva};

#[test]
fn a_truncated_number_table_cannot_choose_the_wrong_parent() {
    let sections = [8, 4, 4].map(|rva| OutSec {
        name: vec![],
        chars: 0,
        align: 1,
        size: 12,
        rva,
        file_off: 0,
        has_raw: false,
        initialized_size: None,
    });
    let parent = |numbers: &[u16]| section_at_rva(&sections, numbers, 10).map(|id| id.index());
    assert_eq!(parent(&[1, 0]), None);
    assert_eq!(parent(&[1, 0, 1, 2]), None);
    assert_eq!(parent(&[1, 0, 1]), Some(2));
    assert_eq!(parent(&[1, 1, 1]), Some(1));
    assert_eq!(parent(&[0, 0, 0]), None);
}
