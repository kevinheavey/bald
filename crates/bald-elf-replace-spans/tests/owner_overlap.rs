use bald_elf_replace_spans::owners_overlap;

#[test]
fn final_ownership_counts_bytes_across_owners() {
    let ranges = [(7, 16, 80), (2, 96, 4), (7, 20, 2), (9, 18, 0)];
    assert!(!owners_overlap(ranges.into_iter()));
    assert!(owners_overlap(ranges.into_iter().chain([(3, 95, 1)])));
    assert!(owners_overlap([(1, u64::MAX - 1, 5), (2, u64::MAX, 1)].into_iter()));
}
