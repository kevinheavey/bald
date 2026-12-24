use bald_codeview_types::{FIRST, Index, Space, Table, merge_records_after, parse_record};

#[test]
fn cycle_fallback_finishes_active_ancestors_and_reuses_seeded_dependencies() {
    // A seeded leaf, an ancestor of the 2 <-> 3 cycle, and a later
    // duplicate of that ancestor. The two ancestors must deduplicate.
    let raw = [0x74, FIRST + 2, FIRST + 3, FIRST + 2, FIRST + 2].map(|dependency| {
        let mut record = vec![14, 0, 1, 0x12, 2, 0, 0, 0];
        record.extend_from_slice(&FIRST.to_le_bytes());
        record.extend_from_slice(&dependency.to_le_bytes());
        record
    });
    let mut refs = Vec::new();
    let records: Vec<_> = raw.iter().map(|r| parse_record(r, &mut refs).unwrap()).collect();
    let mut table = Table::default();
    let prefix = Index { space: Space::Type, value: table.insert(&raw[0]).unwrap() };
    let map = merge_records_after(&[prefix], &records[1..], &refs, &mut table, &mut Table::default(), &[]).unwrap();
    assert_eq!(map.iter().map(|index| index.value).collect::<Vec<_>>(), [FIRST + 3, FIRST + 1, FIRST + 2, FIRST + 3]);
}

#[test]
fn removed_precompiled_end_is_complete_but_not_a_dependency() {
    use bald_codeview_types::{Map, Record, Reference, merge_records};
    let end = Record { bytes: &[2, 0, 0x14, 0], refs_start: 0, refs_len: 0, space: Space::Type };
    let mut table = Table::default();
    let output = merge_records(std::slice::from_ref(&end), &[], None, &mut table, &mut Table::default()).unwrap();
    assert_eq!(output[0].value, u32::MAX);
    assert!(table.records.is_empty());
    assert!(Map::embedded(output).remap(FIRST, Space::Type).is_err());
    let user = Record { bytes: &[6, 0, 1, 0x10, 0, 0x10, 0, 0], refs_start: 0, refs_len: 1, space: Space::Type };
    let refs = [Reference { at: 4, space: Space::Type }];
    let error = merge_records(&[end, user], &refs, None, &mut table, &mut Table::default()).unwrap_err();
    assert_eq!(error.to_string(), "removed CodeView type referenced");
}

#[test]
fn a_removed_seed_cannot_be_emitted_as_a_type_reference() {
    use bald_codeview_types::{Record, Reference, merge_records_known};
    // The seed describes an earlier stream. A record at that position in the
    // replacement can have an ordinary kind, so target() alone cannot tell.
    let records = [
        Record { bytes: &[6, 0, 1, 0x10, 0x74, 0, 0, 0], refs_start: 0, refs_len: 1, space: Space::Type },
        Record { bytes: &[6, 0, 1, 0x10, 0, 0x10, 0, 0], refs_start: 1, refs_len: 1, space: Space::Type },
    ];
    let refs = [Reference { at: 4, space: Space::Type }; 2];
    let removed = Index { space: Space::Type, value: u32::MAX };
    let mut types = Table::default();
    let mut ids = Table::default();
    for result in [
        merge_records_after(&[removed], &records[1..], &refs, &mut types, &mut ids, &[]),
        merge_records_after(&[], &records, &refs, &mut types, &mut ids, &[(0, removed)]),
        merge_records_known(&records, &refs, None, &mut types, &mut ids, &[Some(removed), None]),
    ] {
        assert_eq!(result.unwrap_err().to_string(), "removed CodeView type referenced");
    }
    assert!(types.records.is_empty());
}

#[test]
fn self_cycles_reuse_indices_and_removed_seeds_are_canonical() {
    use bald_codeview_types::merge_records_known;
    let raw = [FIRST, FIRST + 1, FIRST + 2].map(|dependency| {
        let mut record = vec![10, 0, 1, 0x12, 1, 0, 0, 0];
        record.extend_from_slice(&dependency.to_le_bytes());
        record
    });
    let mut refs = Vec::new();
    let records: Vec<_> = raw.iter().map(|r| parse_record(r, &mut refs).unwrap()).collect();
    let removed = Index { space: Space::Id, value: u32::MAX };
    let map = merge_records_known(
        &records,
        &refs,
        None,
        &mut Table::default(),
        &mut Table::default(),
        &[None, None, Some(removed)],
    )
    .unwrap();
    assert_eq!(map, [FIRST, FIRST, u32::MAX].map(|value| Index { space: Space::Type, value }));
}
