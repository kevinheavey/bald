use super::{DROPPED, OutputSectionId, Placement};
use bald_layout_placement::{EH_FRAME_SEC, MERGE_SEC, PlacementTarget};

fn output() -> OutputSectionId {
    let id = kani::any::<u32>();
    kani::assume(u64::from(id) < PlacementTarget::OUTPUT_SECTION_CAPACITY);
    OutputSectionId::from_u32(id)
}

fn section() -> Placement {
    let out_sec = match kani::any::<u8>() {
        0 => DROPPED,
        1 => MERGE_SEC,
        2 => EH_FRAME_SEC,
        _ => output().into(),
    };
    Placement { out_sec, offset: kani::any() }
}

// Model the ordered collection of two files. Once the plan succeeds,
// dropping its inputs must preserve all offsets and other placements.
#[kani::proof]
#[kani::unwind(5)]
fn retiring_the_plan_only_changes_contributing_sections() {
    let target = output();
    let before = [[section(), section()], [section(), section()]];
    let sizes: [[u64; 2]; 2] = kani::any();
    let mut inputs = [super::InputSectionId::from_u32(0, 0); 4];
    let mut n = 0;
    for file in 0..2 {
        for input in super::tables(file, before[file].iter().enumerate(), target, |i| sizes[file][i]) {
            inputs[n] = input;
            n += 1;
        }
    }
    let mut after = before;
    let [first, second] = &mut after;
    super::retire(&mut [first, second], &inputs[..n]);
    for file in 0..2 {
        for i in 0..2 {
            let old = before[file][i];
            let new = after[file][i];
            let planned = old.out_sec == target.into() && sizes[file][i] > 0;
            let expected = if planned { DROPPED } else { old.out_sec };
            assert!(new.out_sec == expected);
            assert!(new.offset == old.offset);
        }
    }
    kani::cover!(n == 4, "all four entries retire");
    kani::cover!(n == 0 && before[1][1].out_sec == target.into(), "empty input untouched");
    kani::cover!(
        n == 1 && inputs[0].file().index() == 1 && inputs[0].section().index() == 0,
        "second file, first section"
    );
}
