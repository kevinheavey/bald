use bald_codeview_incremental::{known, merge_prefix};
use bald_codeview_types::{Records, Table};

const EMPTY: &[u8] = &[6, 0, 1, 0x12, 0, 0, 0, 0];
const ONE: &[u8] = &[10, 0, 1, 0x12, 1, 0, 0, 0, 0x74, 0, 0, 0];

#[test]
fn prefixes_end_at_the_next_record_and_keep_a_fresh_header() {
    let mut types = Records::default();
    types.bytes[..56].fill(0xff);
    types.push(EMPTY).unwrap();
    types.push(ONE).unwrap();
    let old = [types, Records::default()];
    for n in 0..=2 {
        let result = merge_prefix(&[], &old, [n, 0]).unwrap();
        let prefix = &result.records[0];
        assert_eq!(prefix.len(), n);
        assert_eq!(&prefix.bytes[..56], &[0; 56]);
        assert_eq!(prefix.iter().collect::<Vec<_>>(), [EMPTY, ONE][..n]);
    }
    assert!(merge_prefix(&[], &old, [3, 0]).is_err());
}

#[test]
fn a_foreign_reference_vector_must_cover_the_parsed_ranges() {
    let raw = [&4u32.to_le_bytes()[..], ONE].concat();
    let mut graph = known::parse(&raw).unwrap();
    let other = [&4u32.to_le_bytes()[..], EMPTY].concat();
    graph.references = known::parse(&other).unwrap().references;
    assert!(known::known(&graph, &Table::default(), &Table::default()).is_err());
}

#[test]
fn a_prefix_must_start_after_the_header_and_stay_in_bounds() {
    let mut types = Records::default();
    types.push(EMPTY).unwrap();
    types.push(ONE).unwrap();
    let mut old = [types, Records::default()];
    old[0].offsets[0] = 55;
    assert!(merge_prefix(&[], &old, [1, 0]).is_err());
    old[0].offsets[0] = 56;
    old[0].offsets[1] = u32::MAX;
    assert!(merge_prefix(&[], &old, [1, 0]).is_err());
    assert!(merge_prefix(&[], &old, [2, 0]).is_err());
}
