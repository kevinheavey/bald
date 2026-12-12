use bald_layout_merge_types::OutputSectionId;
use bald_layout_placement::{DROPPED, EH_FRAME_SEC, MERGE_SEC, Placement};

#[test]
fn merge_map_inputs_require_a_tag_and_a_full_width_index() {
    for target in [DROPPED, EH_FRAME_SEC, OutputSectionId::from_u32(5).into()] {
        assert!(Placement { out_sec: target, offset: 0 }.checked_merge_map().is_none());
    }
    let mut placement = Placement { out_sec: MERGE_SEC, offset: u64::from(u32::MAX) };
    assert_eq!(placement.checked_merge_map().unwrap().get(), u32::MAX);
    placement.offset += 1;
    assert!(placement.checked_merge_map().is_none());
}
