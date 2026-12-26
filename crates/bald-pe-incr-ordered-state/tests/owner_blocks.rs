use bald_cache_codec::Cursor;
use bald_pe_incr_ordered_state::ActiveGroups;
use bald_pe_incr_ordered_state::OwnerUpdate;
use bald_pe_incr_ordered_state::{Groups, OrderedGroup, OrderedOwners, Owner, OwnerBlock, Proof, Row};

#[test]
fn variable_owner_blocks_and_appended_updates_round_trip() {
    let owners = [
        Owner { id: 1, groups: ActiveGroups::from_mask(1).unwrap(), shapes: [[1; 16], [0; 16]] },
        Owner { id: 3, groups: ActiveGroups::from_mask(2).unwrap(), shapes: [[0; 16], [3; 16]] },
        Owner { id: 7, groups: ActiveGroups::from_mask(3).unwrap(), shapes: [[7; 16], [8; 16]] },
    ];
    for count in [0, 1, 2, 9, 257] {
        let mut rows: [Vec<Row>; 2] = std::array::from_fn(|_| Vec::new());
        for ordinal in 0..count {
            for owner in owners.iter().rev() {
                for (id, rows) in rows.iter_mut().enumerate() {
                    if owner.groups.mask() & (1 << id) == 0 {
                        continue;
                    }
                    rows.push(Row {
                        owner: owner.id,
                        ordinal,
                        output: id as u32,
                        alignment: 1 << (ordinal % 14),
                        offset: u64::MAX - 4096 + u64::from(ordinal),
                        len: if ordinal % 3 == 0 { 0 } else { 8 },
                        key: [vec![0xff, 0], ordinal.to_le_bytes().to_vec(), vec![0xfe; ordinal as usize % 17]]
                            .concat(),
                        name: if id == 0 { b".tls$M".to_vec() } else { b".CRT$XLM".to_vec() },
                        definitions: (0..ordinal % 8).map(|n| ((1u128 << 100) + u128::from(n), n)).collect(),
                    });
                }
            }
        }
        let base = owners.map(|o| o.base().unwrap());
        let proof = Proof::record([&rows[0], &rows[1]], OrderedOwners::checked(&base).unwrap());
        let mut blocks = Vec::new();
        for owner in owners.iter().rev() {
            for id in OrderedGroup::ALL {
                let owned: Vec<_> = rows[id.index()].iter().filter(|row| row.owner == owner.id).collect();
                if !owned.is_empty() {
                    blocks.push(OwnerBlock::record(id, owner.id, owned.iter().copied()));
                }
            }
        }
        let assembled = Proof::from_blocks(blocks, OrderedOwners::checked(&base).unwrap());
        assert_eq!(assembled.bytes(), proof.bytes());
        let recorded = Proof::borrowed(proof.bytes()).unwrap();
        for (id, rows) in rows.iter().enumerate() {
            let mut by_owner = rows.clone();
            by_owner.sort_by_key(|row| row.owner);
            assert_eq!(recorded.rows(bald_pe_incr_ordered_state::OrderedGroup::ALL[id]).unwrap(), by_owner);
        }
        for owner in owners {
            assert_eq!(recorded.owner(owner.id), Some(Some(owner)));
        }
        let mut groups = Groups::new(Proof::borrowed(proof.bytes()).unwrap());
        groups.extents = [
            bald_pe_incr_ordered_state::TableExtent::new(3, 1u64 << 40, 8192),
            bald_pe_incr_ordered_state::TableExtent::new(4, 16, 32),
        ];
        for owner in owners {
            groups.updates.insert(
                owner.id,
                OwnerUpdate {
                    owner,
                    rows: std::array::from_fn(|id| rows[id].iter().filter(|r| r.owner == owner.id).cloned().collect()),
                },
            );
        }
        // A retired owner's empty blocks still carry their counted payloads.
        groups.updates.insert(
            8,
            OwnerUpdate {
                owner: Owner { id: 8, groups: ActiveGroups::from_mask(0).unwrap(), shapes: [[0; 16]; 2] },
                rows: Default::default(),
            },
        );
        for prefix in [Vec::new(), vec![0x5a; 7], vec![0xff; 4097]] {
            let mut actual = prefix.clone();
            groups.encode_updates(&mut actual);
            assert_eq!(&actual[..prefix.len()], prefix);
            let mut cursor = Cursor::new(&actual[prefix.len()..]);
            let restored = Groups::decode_updates(Proof::borrowed(proof.bytes()).unwrap(), &mut cursor, 9).unwrap();
            assert!(cursor.is_done());
            assert_eq!(restored.updates, groups.updates);
            assert_eq!(restored.extents, groups.extents);
            for owner in owners {
                assert_eq!(restored.updates[&owner.id].rows, groups.updates[&owner.id].rows);
            }
            assert!(restored.updates[&8].rows.iter().all(Vec::is_empty));
        }
    }
    assert!(
        Proof::record([&[], &[]], bald_pe_incr_ordered_state::OrderedOwners::checked(&[]).unwrap()).bytes().is_empty()
    );
}

#[test]
fn only_updates_can_retire_an_owner_and_extents_must_be_addressable() {
    use bald_pe_incr_ordered_state::{OrderedDefinitions, TableExtent};
    assert!(ActiveGroups::from_mask(4).is_none());
    assert!(Owner { id: 1, groups: ActiveGroups::default(), shapes: [[0; 16]; 2] }.base().is_none());
    assert_eq!(TableExtent::new(0, 0, 0), None);
    assert_eq!(TableExtent::new(0, u64::MAX, 1), None);
    assert_eq!(TableExtent::new(0, 3, 5).unwrap().bounds(), (3, 8));
    let defs = OrderedDefinitions::from(vec![(3, 10), (1, 4), (3, 10)]);
    assert_eq!(&*defs, &[(1, 4), (3, 10)]);
}
