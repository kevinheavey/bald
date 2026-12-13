#![cfg(not(kani))]

//! Isolate the unwind padding pass. The active rows and FDEs are
//! normally verified separately against input objects.
use bald_validate_elf::{Elf, ReadError, Section, Segment};
use bald_validate_history::unwind::frame_spare;

const HEADER: usize = 0x100;
const FRAME: usize = HEADER + 0x10000 + 96;
const LIMIT: usize = FRAME + 0x40000 + 128;

fn layout(rows: usize) -> Elf<'static> {
    let header = Section {
        name: b".eh_frame_hdr",
        kind: 1,
        flags: 2,
        addr: HEADER as u64,
        offset: HEADER as u64,
        size: (12 + rows * 8) as u64,
        align: 4,
        entsize: 0,
        link: 0,
        info: 0,
        data: &[],
    };
    let frame = Section { name: b".eh_frame", addr: FRAME as u64, offset: FRAME as u64, size: 64, align: 8, ..header };
    let load =
        Segment { kind: 1, flags: 4, offset: 0, vaddr: 0, filesz: LIMIT as u64, memsz: LIMIT as u64, align: 4096 };
    Elf {
        kind: 3,
        entry: 0,
        phoff: 64,
        sections: vec![header, frame],
        segments: vec![load],
        symbols: Vec::new(),
        relas: Vec::new(),
    }
}

#[test]
fn unwind_retirement_growth_and_reset() {
    let full = layout(4);
    let short = layout(1);
    let grown = layout(2);
    let mut first = vec![0; LIMIT];
    let row = HEADER + 12 + 8;
    first[row..row + 24].fill(42);
    frame_spare(&full, &first, None).unwrap();
    frame_spare(&short, &first, Some((&full, &first))).unwrap();
    assert!(matches!(frame_spare(&short, &first, None), Err(ReadError::Unsupported(_))));

    let mut changed = first.clone();
    changed[row..row + 8].fill(53);
    frame_spare(&grown, &changed, Some((&short, &first))).unwrap();
    frame_spare(&short, &changed, Some((&grown, &changed))).unwrap();
    frame_spare(&short, &changed, Some((&short, &changed))).unwrap();
    // Reject the older source, a partial clear, and corruption of
    // both boundaries of each inactive span.
    let reject = |bytes: &[u8], old: &[u8]| {
        assert!(matches!(frame_spare(&short, bytes, Some((&short, old))), Err(ReadError::Malformed(_))));
    };
    reject(&first, &changed);
    for at in [row, row + 23, FRAME - 1, FRAME + 64, LIMIT - 1] {
        let mut bad = changed.clone();
        bad[at] = if bad[at] == 0 { 1 } else { 0 };
        reject(&bad, &changed);
    }
    let clear = vec![0; LIMIT];
    frame_spare(&short, &clear, Some((&short, &changed))).unwrap();
    reject(&changed, &clear);
    reject(&changed, &changed[..FRAME - 1]);
    for i in [0, 1] {
        let mut moved = layout(1);
        moved.sections[i].addr += 8;
        assert!(matches!(frame_spare(&short, &changed, Some((&moved, &changed))), Err(ReadError::Malformed(_))));
    }
}
