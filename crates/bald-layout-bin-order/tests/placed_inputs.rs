use bald_input_types::InputSectionId;
use bald_layout_bin_order::placed_inputs;
use bald_layout_merge_types::OutputSectionId;
use bald_layout_placement::{DROPPED, EH_FRAME_SEC, MERGE_SEC, Placement, Placements};

#[test]
fn placement_order_precedes_output_and_offset_order() {
    let a = OutputSectionId::from_u32(3);
    let b = OutputSectionId::from_u32(4);
    let first = [DROPPED, b.into(), MERGE_SEC, a.into()].map(|out_sec| Placement { out_sec, offset: 50 });
    let last = [a.into(), EH_FRAME_SEC].map(|out_sec| Placement { out_sec, offset: 7 });
    let id = InputSectionId::from_usize_unchecked;
    let actual: Vec<_> =
        placed_inputs(&[Placements::from_values(&first), Placements::default(), Placements::from_values(&last)])
            .collect();
    assert_eq!(actual, [(b, 50, id(0, 1)), (a, 50, id(0, 3)), (a, 7, id(2, 0))]);
}
