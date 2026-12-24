use bald_arm_exidx_walk::{Description, NO_INPUT, room, table_references, unwind_kind, walk};
use bald_elf_arm::EXIDX_CANTUNWIND;
use bald_test_support_par::par;

#[test]
fn unwind_references_preserve_membership_for_arbitrary_offsets() {
    for count in [0, 1, 2, 7, 257, 1024] {
        let mut offsets: Vec<_> = (0..count as u64 * 8 + 16).filter(|at| (at * 73 + at / 11) % 13 < 3).collect();
        offsets.extend([0, 4, 4, u64::from(u32::MAX) + 5, u64::MAX]);
        for reverse in [false, true] {
            if reverse {
                offsets.reverse();
            }
            let references = table_references(count, offsets.iter().copied());
            assert_eq!(references.len(), count);
            for (entry, &referenced) in references.iter().enumerate() {
                let expected = offsets.contains(&(entry as u64 * 8 + 4));
                assert_eq!(referenced, expected, "entry {entry}");
                for word in [0, EXIDX_CANTUNWIND, 0x8000_0000, 0x80b0_b0b0] {
                    assert!(unwind_kind(word, referenced) == unwind_kind(word, expected));
                    if referenced {
                        assert!(unwind_kind(word, referenced) == Description::Table);
                    }
                }
            }
        }
        assert_eq!(table_references(count, std::iter::empty()), vec![false; count]);
    }
}

/// Run with --release --ignored --nocapture. Measures the membership work
/// in unwind reservation, including temporary allocation and destruction.
#[test]
#[ignore = "component performance measurement"]
fn unwind_reference_scaling() {
    use std::{hint::black_box, time::Instant};
    for count in [1, 16, 1024, 16_384] {
        for shape in ["text", "mixed", "reversed"] {
            let mut offsets: Vec<_> = (0..count as u64)
                .flat_map(|entry| {
                    let base = entry * 8;
                    match shape {
                        "text" => vec![base],
                        "mixed" => vec![base, base + 4],
                        _ => vec![base + 4],
                    }
                })
                .collect();
            if shape == "reversed" {
                offsets.reverse();
            }
            let expected: Vec<_> = (0..count).map(|entry| offsets.contains(&(entry as u64 * 8 + 4))).collect();
            assert_eq!(table_references(count, offsets.iter().copied()), expected);
            let iterations = if count >= 16_384 { 5 } else { 1000 };
            let start = Instant::now();
            for _ in 0..iterations {
                black_box(table_references(black_box(count), black_box(&offsets).iter().copied()));
            }
            println!("entries={count} shape={shape} iterations={iterations} ns={}", start.elapsed().as_nanos());
        }
    }
}

#[test]
fn synthetic_prefix_does_not_reserve_required_unwind_coverage() {
    let entries = vec![
        (0, 0, 0, Description::CantUnwind, NO_INPUT),
        (0, 4, 1, Description::Inline(0x80a8b0b0), NO_INPUT),
        (0, 8, 1, Description::Inline(0x80a8b0b0), NO_INPUT),
        (0, 12, 1, Description::Inline(0x80a8b0b0), NO_INPUT),
        (0, 16, 1, Description::Inline(0x80a8b0b0), NO_INPUT),
    ];
    assert_eq!(par(|par| room(par, &mut entries.clone(), 4, true, true, None)), 4);
    assert_eq!(par(|par| room(par, &mut entries.clone(), 4, true, false, None)), 5);
    let mut used_thunk = entries;
    used_thunk[0].2 = 1;
    assert_eq!(par(|par| room(par, &mut used_thunk, 4, true, false, None)), 6);
}

#[test]
fn walk_names_the_input_entries_it_drops() {
    // Input (1, 1) holds four CANTUNWIND entries; input (1, 2), after it,
    // a CANTUNWIND and three equal inline descriptions, the last of which
    // names no input.
    let inline = Description::Inline(0x80a8b0b0);
    let mut entries: Vec<_> = (1..=4).map(|order| (0, 0, order, Description::CantUnwind, (1, 1))).collect();
    entries.push((0, 16, 4, inline, NO_INPUT));
    entries.extend((2..=3).map(|order| (0, 16, order, inline, (1, 2))));
    entries.push((0, 16, 1, Description::CantUnwind, (1, 2)));
    let (kept, dropped) = par(|par| walk(par, &mut entries, true, true, true, None));
    assert_eq!(kept, (3, false));
    assert_eq!(dropped, [(1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 2, 0), (1, 2, 2)]);
    assert_eq!(par(|par| walk(par, &mut entries, false, false, false, None)).0, (4, false));
}
