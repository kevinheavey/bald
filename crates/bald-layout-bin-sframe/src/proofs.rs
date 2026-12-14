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

// The per-file iterator that feeds the parallel collector. Check the
// entire sequence against the placement tags, independent of decoding.
#[kani::proof]
#[kani::unwind(6)]
fn only_mapped_nonempty_tables_reach_the_planner() {
    let file: u32 = kani::any();
    let target = output();
    let placements = [section(), section(), section(), section()];
    let sizes: [u64; 4] = kani::any();
    let n = kani::any_where(|n: &usize| *n <= placements.len());
    let mut tables = super::tables(file as usize, &placements[..n], target, |i| {
        assert!(placements[i].out_sec == target.into());
        sizes[i]
    });
    let mut mask = 0u8;
    let mut empty = false;
    for i in 0..n {
        if placements[i].out_sec != target.into() {
            continue;
        }
        if sizes[i] == 0 {
            empty = true;
            continue;
        }
        let actual = tables.next();
        assert!(actual == Some(super::InputSectionId::from_u32(file, i as u32)));
        mask |= 1 << i;
    }
    assert!(tables.next().is_none());
    kani::cover!(empty && mask == 0 && n == 4, "empty tables only");
    kani::cover!(empty && mask == 5 && sizes[1] == 0 && placements[1].out_sec == target.into(), "empty between tables");
    kani::cover!(mask == 15 && file == u32::MAX && sizes[3] == u64::MAX, "full file and size widths");
    kani::cover!(
        mask == 8
            && placements[0].out_sec == MERGE_SEC
            && placements[1].out_sec == EH_FRAME_SEC
            && placements[2].out_sec == DROPPED,
        "reserved targets"
    );
}

// Model the ordered collection of two files. Once the plan succeeds,
// dropping its inputs must preserve all offsets and other placements.
#[kani::proof]
#[kani::unwind(6)]
fn retiring_the_plan_only_changes_contributing_sections() {
    let target = output();
    let before = [[section(), section()], [section(), section()]];
    let sizes: [[u64; 2]; 2] = kani::any();
    let mut inputs = [super::InputSectionId::from_u32(0, 0); 4];
    let mut n = 0;
    for file in 0..2 {
        for input in super::tables(file, &before[file], target, |i| sizes[file][i]) {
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
