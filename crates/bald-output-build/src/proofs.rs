use super::{
    FileOffset, OutputSectionId, add_counts, chunk_start, file_starts, scatter_file, section_spans, stage_copy,
};

// This is the common contract between the two stages. For an empty
// group the production cursor stays at zero and is never used.
fn bases(totals: [u32; 2], reverse: bool) -> [u32; 2] {
    let mut base = [0; 2];
    let later = usize::from(!reverse);
    if totals[later] != 0 {
        base[later] = totals[1 - later];
    }
    base
}

// Use the library sort contract for zero, one or two elements. The
// production key function and the comparisons against file order remain.
#[allow(dead_code, reason = "used by kani::stub")]
fn sort_two(items: &mut [OutputSectionId], mut key: impl FnMut(&OutputSectionId) -> FileOffset) {
    assert!(items.len() <= 2);
    if items.len() == 2 && key(&items[1]) < key(&items[0]) {
        items.swap(0, 1);
    }
}

#[kani::proof]
#[kani::stub(super::sort_sections, sort_two)]
#[kani::unwind(3)]
fn spans_order_nonempty_sections_by_file_offset() {
    let totals = [kani::any::<u32>(), kani::any::<u32>()];
    kani::assume(totals[0] <= 4 && totals[1] <= 4 - totals[0]);
    let reverse: bool = kani::any();
    let (spans, base, total) = section_spans(&totals, |s| FileOffset::new((s.index() ^ usize::from(reverse)) as u64));
    let expected = bases(totals, reverse);
    assert_eq!(base[0], expected[0]);
    assert_eq!(base[1], expected[1]);
    let mut cursor = 0;
    let mut span = 0;
    for section in [usize::from(reverse), usize::from(!reverse)] {
        let count = totals[section] as usize;
        if count != 0 {
            assert_eq!(spans[span].output_section.index(), section);
            assert_eq!(spans[span].range(), cursor..cursor + count);
            span += 1;
            cursor += count;
        }
    }
    assert_eq!(span, spans.len());
    assert_eq!(cursor, total);
    kani::cover!(span == 2 && reverse, "both sections in reverse order");
    kani::cover!(total == 0, "no contributions");
}

// Two files in one chunk, two input sections each. Their effective
// lengths after deletion are zero (skip) or one. Section offsets differ.
#[kani::proof]
#[kani::unwind(3)]
fn dense_schedule_matches_serial_section_and_file_order() {
    let copy: [bool; 4] = [kani::any(), kani::any(), kani::any(), kani::any()];
    let dest: [bool; 4] = [kani::any(), kani::any(), kani::any(), kani::any()];
    let reverse: bool = kani::any();
    let mut files = [Vec::with_capacity(2), Vec::with_capacity(2)];
    let mut counts = [[0; 2]; 2];
    let split: bool = kani::any();
    let mut chunks = [[0; 2]; 2];
    for f in 0..2 {
        for i in 0..2 {
            let id = 2 * f + i;
            let section = OutputSectionId::from_usize_unchecked(usize::from(dest[id]));
            stage_copy(&mut files[f], &mut counts[f], i, section, FileOffset::new(id as u64), u64::from(copy[id]));
        }
        add_counts(&mut chunks[if split { f } else { 0 }], &counts[f]);
    }
    let mut totals = [0; 2];
    add_counts(&mut totals, &chunks[0]);
    if split {
        add_counts(&mut totals, &chunks[1]);
    }
    let total = (totals[0] + totals[1]) as usize;
    assert!(total <= 4);
    let mut base = bases(totals, reverse);
    let mut starts = [[0; 2]; 2];
    let mut local = chunk_start(&mut base, &chunks[0]);
    file_starts(&mut starts[0], &mut local, &counts[0]);
    if split {
        local = chunk_start(&mut base, &chunks[1]);
    }
    file_starts(&mut starts[1], &mut local, &counts[1]);
    assert!(base[0] == local[0] && base[1] == local[1]);
    let mut slots = [None; 4];
    for f in [1, 0] {
        scatter_file(&files[f], &mut starts[f], |at, job| {
            assert!(at < total && slots[at].is_none());
            slots[at] = Some((f * 2 + job.shndx.index(), job.outsec.index()));
        });
    }
    let mut cursor = 0;
    let mut span = 0;
    for group in [reverse, !reverse] {
        let start = cursor;
        for file in 0..2 {
            for input in 0..2 {
                let id = file * 2 + input;
                if copy[id] && dest[id] == group {
                    assert_eq!(slots[cursor], Some((id, usize::from(group))));
                    cursor += 1;
                }
            }
        }
        if start != cursor {
            span += 1;
        }
    }
    assert_eq!(total, cursor);
    kani::cover!(total == 3 && span == 2 && reverse, "one skipped and reversed output order");
    kani::cover!(files[0].is_empty() && total == 2, "empty first file");
    kani::cover!(total == 4 && span == 1 && split, "both chunks contribute to one span");
    kani::cover!(total == 4 && span == 1 && !split, "both files in the same chunk");
}
