use bald_elf_replace_spans::Spans;

#[test]
fn empty_input_sections_never_own_a_neighbours_first_byte() {
    let spans = Spans::new([(0x2000, 0), (0x3000, 16), (0x4000, 0)]);
    assert!(!spans.contains(0x2000));
    assert!(spans.contains(0x3000));
    assert!(spans.contains(0x300f));
    assert!(!spans.contains(0x3010));
    assert!(!spans.contains(0x4000));
}

#[test]
fn ownership_includes_the_last_byte_but_never_wraps_to_zero() {
    let top = u64::MAX;
    for (start, size) in [(top, 1), (top - 1, 2), (top - 3, top)] {
        let spans = Spans::new([(start, size)]);
        assert!(spans.contains(start));
        assert!(spans.contains(top));
        assert!(!spans.contains(0));
    }
    assert!(!Spans::new([(0, top), (top, 0)]).contains(top));
}

#[test]
fn adjacent_sections_cover_their_bytes_and_preserve_a_one_byte_gap() {
    let top = u64::MAX;
    let spans = Spans::new([(top, 1), (top - 5, 2), (top - 1, 1), (top - 3, 1), (top - 2, 0)]);
    for offset in 0..=6 {
        assert_eq!(spans.contains(top - offset), matches!(offset, 0 | 1 | 3 | 4 | 5));
    }
}

#[test]
fn membership_keeps_every_gap_after_compacting_unsorted_sections() {
    for count in [7, 8, 9, 31, 32, 33, 257] {
        let ranges = (0..count).rev().flat_map(|i| [(8 * i + 3, 2), (8 * i + 1, 3), (8 * i, 0)]);
        let spans = Spans::new(ranges);
        for address in 0..=8 * count {
            assert_eq!(spans.contains(address), matches!(address % 8, 1..=4));
        }
    }
}
