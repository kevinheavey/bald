use bald_pe_incr_ordered_state::ActiveGroups;
use bald_pe_incr_ordered_state::{CALLBACKS, Owner, Proof, Row, TLS};

#[test]
fn empty_markers_duplicate_names_and_large_offsets_round_trip() {
    let rows: Vec<Row> = (0..257)
        .map(|i| Row {
            definitions: vec![(u128::from(i) + 1, 0)].into(),
            owner: i % 17,
            ordinal: i,
            output: 3,
            alignment: 16,
            offset: (1u64 << 40) + u64::from(i) * 32,
            len: if i == 256 { 0 } else { 4 },
            key: format!(".tls$M\0#{i}").into_bytes(),
            name: b".tls$M".to_vec(),
        })
        .collect();
    let owners: Vec<Owner> = (0..17)
        .map(|id| Owner { id, groups: ActiveGroups::from_mask(1).unwrap(), shapes: [[id as u8; 16], [0; 16]] })
        .collect();
    let proof = Proof::record(
        [&rows, &[]],
        bald_pe_incr_ordered_state::OrderedOwners::checked(
            &owners.iter().map(|o| o.base().unwrap()).collect::<Vec<_>>(),
        )
        .unwrap(),
    );
    let borrowed = Proof::borrowed(proof.bytes()).unwrap();
    let mut ordered = rows.clone();
    ordered.sort_by_key(|r| r.owner);
    assert_eq!(borrowed.rows(TLS), Some(ordered));
    for id in 0..17 {
        assert_eq!(borrowed.owner_rows(id, TLS), Some(rows.iter().filter(|r| r.owner == id).cloned().collect()));
    }
    for owner in &owners {
        assert_eq!(borrowed.owner(owner.id), Some(Some(*owner)));
    }
    assert_eq!(borrowed.owner(17), Some(None));
    assert_eq!(borrowed.rows(CALLBACKS), Some(Vec::new()));
    for end in 1..proof.bytes().len() {
        assert!(Proof::borrowed(&proof.bytes()[..end]).is_none());
    }
    let mut corrupt = proof.bytes().to_vec();
    corrupt[8 + 8 + owners.len() * 72 + 16 + 8 + 8] ^= 1;
    let corrupted = Proof::borrowed(&corrupt).unwrap();
    assert!(corrupted.rows(TLS).is_none());
    assert!(corrupted.owner_rows(0, TLS).is_none());
    assert_eq!(corrupted.owner_rows(5, TLS), borrowed.owner_rows(5, TLS));
    assert_eq!(corrupted.rows(CALLBACKS), Some(Vec::new()));
}

#[test]
fn owner_retirement_new_owners_and_return_to_original_shape_are_sparse() {
    use bald_cache_codec::Cursor;
    use bald_pe_incr_ordered_state::Groups;
    let original = Owner { id: 0, groups: ActiveGroups::from_mask(1).unwrap(), shapes: [[3; 16], [0; 16]] };
    let proof = Proof::record(
        [&[], &[]],
        bald_pe_incr_ordered_state::OrderedOwners::checked(&[original.base().unwrap()]).unwrap(),
    );
    let mut groups = Groups::new(Proof::borrowed(proof.bytes()).unwrap());
    groups
        .note(Owner { groups: ActiveGroups::from_mask(0).unwrap(), shapes: [[0; 16]; 2], ..original }, Default::default)
        .unwrap();
    groups
        .note(
            Owner { id: 1, groups: ActiveGroups::from_mask(2).unwrap(), shapes: [[0; 16], [7; 16]] },
            Default::default,
        )
        .unwrap();
    groups.extents[1] = bald_pe_incr_ordered_state::TableExtent::new(3, 0x1230, 0x100);
    let mut bytes = Vec::new();
    groups.encode_updates(&mut bytes);
    let restored =
        Groups::decode_updates(Proof::borrowed(proof.bytes()).unwrap(), &mut Cursor::new(&bytes), 2).unwrap();
    assert_eq!(restored.owner(0).unwrap().unwrap().groups.mask(), 0);
    assert_eq!(restored.owner(1).unwrap().unwrap().groups.mask(), 2);
    assert!(restored.projected.is_empty());
    assert_eq!(restored.extents, groups.extents);
    assert!(Groups::decode_updates(Proof::borrowed(proof.bytes()).unwrap(), &mut Cursor::new(&bytes), 1).is_none());
    groups.note(original, Default::default).unwrap();
    groups
        .note(Owner { id: 1, groups: ActiveGroups::from_mask(0).unwrap(), shapes: [[0; 16]; 2] }, Default::default)
        .unwrap();
    assert!(groups.updates.is_empty());
}

#[test]
fn a_patch_can_introduce_groups_without_an_immutable_seed() {
    use bald_cache_codec::Cursor;
    use bald_pe_incr_ordered_state::Groups;
    let mut bytes = Vec::new();
    Groups::encode_option(None, &mut bytes);
    let mut cursor = Cursor::new(&bytes);
    assert!(Groups::decode_option(&[], &mut cursor, 1).unwrap().is_none());
    assert!(cursor.is_done());
    let mut groups = Groups::new(Proof::default());
    groups
        .note(Owner { id: 0, groups: ActiveGroups::from_mask(1).unwrap(), shapes: [[1; 16], [0; 16]] }, || {
            [
                vec![Row {
                    owner: 0,
                    ordinal: 2,
                    output: 1,
                    alignment: 4,
                    offset: 0,
                    len: 4,
                    key: b".tls$M\0#0".to_vec(),
                    name: b".tls$M".to_vec(),
                    definitions: vec![(19, 0)].into(),
                }],
                Vec::new(),
            ]
        })
        .unwrap();
    bytes.clear();
    Groups::encode_option(Some(&groups), &mut bytes);
    let mut cursor = Cursor::new(&bytes);
    let restored = Groups::decode_option(&[], &mut cursor, 1).unwrap().unwrap();
    assert!(cursor.is_done());
    assert_eq!(restored.owner(0), groups.owner(0));
    assert_eq!(restored.updates[&0].rows, groups.updates[&0].rows);
    for end in 0..bytes.len() {
        assert!(Groups::decode_option(&[], &mut Cursor::new(&bytes[..end]), 1).is_none());
    }
}
