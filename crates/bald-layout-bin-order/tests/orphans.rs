use bald_input_types::InputSectionId;
use bald_layout_bin_order::ranked_orphans;
use bald_layout_merge_types::OutputSectionId;
use bald_layout_placement::{DROPPED, EH_FRAME_SEC, MERGE_SEC, Placement, Placements};

#[test]
fn only_ordinary_unplanned_sections_keep_the_requested_rank() {
    let a = OutputSectionId::from_u32(3);
    let b = OutputSectionId::from_u32(4);
    let first = [a.into(), b.into(), DROPPED, EH_FRAME_SEC].map(|out_sec| Placement { out_sec, offset: 0 });
    let second = [MERGE_SEC, a.into()].map(|out_sec| Placement { out_sec, offset: 0 });
    let id = InputSectionId::from_usize_unchecked;
    let wanted = [id(1, 1), id(0, 1), id(1, 0), id(0, 3), id(0, 0), id(0, 2)];
    let actual = ranked_orphans(
        &wanted,
        &[Placements::from_values(&first), Placements::from_values(&second)],
        [b, b].into_iter(),
    );
    assert_eq!(actual, [id(1, 1), id(0, 0)]);
}
