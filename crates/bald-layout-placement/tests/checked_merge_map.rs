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

#[test]
fn emitted_relocations_need_an_output_or_a_rebuilt_unwind_table() {
    let output = OutputSectionId::from_u32(7);
    let unwind = OutputSectionId::from_u32(8);
    for table in [None, Some(unwind)] {
        assert_eq!(DROPPED.relocation_target(table), None);
        assert_eq!(MERGE_SEC.relocation_target(table), None);
        assert_eq!(EH_FRAME_SEC.relocation_target(table), table.map(|target| (target, true)));
        let target = bald_layout_placement::PlacementTarget::from(output);
        assert_eq!(target.relocation_target(table), Some((output, false)));
    }
}
