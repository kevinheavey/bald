use bald_binary_read::endian::{ByteOrder, Le};
use bald_elf_incr_endbr_codec::{Head, Member, Targets, decode, encode};

fn member(heads: Vec<Head>) -> Member {
    Member { bindings: Vec::new(), owner: None, references: Vec::new(), name: String::new(), heads }
}

fn head(offset: u64, section: u32, value: u64, rewritten: bool) -> Head {
    Head {
        offset,
        section,
        value,
        rewritten,
        complete: true,
        baseline: bald_elf_incr_cet_state::Target { count: 0, hard: false, raw: true },
    }
}

#[test]
fn members_preserve_pre_rewrite_bytes_and_source_guards() {
    let members = vec![
        member(Vec::new()),
        Member { name: "unit.o".into(), ..member(vec![head(0x200, 3, 4, true), head(0x210, 6, 0, false)]) },
    ];
    let bytes = encode(&members);
    assert_eq!(decode(&bytes).unwrap(), members);
    for end in 0..bytes.len() {
        assert!(decode(&bytes[..end]).is_none(), "accepted {end}");
    }
    let mut bad_flag = bytes.clone();
    // The second member's last head flag precedes the empty reference count.
    let at = bad_flag.len() - 25;
    bad_flag[at] = 32;
    assert!(decode(&bad_flag).is_none());
    let mut duplicated = members;
    duplicated[1].heads[1].offset = duplicated[1].heads[0].offset;
    assert!(decode(&encode(&duplicated)).is_none());
}

#[test]
fn compact_and_wide_coordinates_preserve_every_bit() {
    for wide in [false, true] {
        for values in [false, true] {
            let members = vec![member(vec![
                head(1, 0, if values { u64::MAX } else { 0 }, true),
                head(if wide { u64::MAX } else { 17 }, u32::MAX, 0, false),
            ])];
            assert_eq!(decode(&encode(&members)).unwrap(), members);
        }
    }
    let dense = vec![member((0..1024).map(|i| head(0x2000 + 96 * i, i as u32, 0, i % 2 == 0)).collect())];
    let bytes = encode(&dense);
    assert!(bytes.len() < 9300);
    assert_eq!(decode(&bytes).unwrap(), dense);
    let mut bad = encode(&[member(vec![head(1, 1, 0, false), head(2, 1, 0, false)])]);
    Le::put_at::<u64>(&mut bad, 33, u64::MAX);
    assert!(decode(&bad).is_none());
    bad[32] = 4;
    assert!(decode(&bad).is_none());
}

#[test]
fn references_keep_relocation_identity_and_reject_ambiguous_or_partial_rows() {
    use bald_elf_incr_endbr_codec::Reference;
    let mut members = vec![Member {
        name: "caller.o".into(),
        references: vec![
            Reference {
                section: 4,
                ordinal: 0,
                targets: Targets::from_slice(&[0x1200]).unwrap(),
                direct: false,
                plain: true,
                executable: false,
            },
            Reference {
                section: 4,
                ordinal: 7,
                targets: Targets::from_slice(&[0x1300, 0x1304]).unwrap(),
                direct: true,
                plain: false,
                executable: true,
            },
        ],
        ..member(Vec::new())
    }];
    let bytes = encode(&members);
    assert_eq!(decode(&bytes).unwrap(), members);
    for end in 0..bytes.len() {
        assert!(decode(&bytes[..end]).is_none());
    }
    members[0].references[1].ordinal = 0;
    assert!(decode(&encode(&members)).is_none());
    members[0].references[1].ordinal = 7;
    members[0].references[0].targets.clear();
    assert!(decode(&encode(&members)).is_none());
    assert!(Targets::from_slice(&[1, 2, 3]).is_none());
    assert!(Targets::from_slice(&[u64::MAX]).is_none());
}

#[test]
fn raw_landing_pads_only_rewrite_without_indirect_or_hard_roots() {
    use bald_elf_incr_cet_state::Target;
    for raw in [false, true] {
        for hard in [false, true] {
            for count in [0, 1, u64::MAX] {
                let target = Target { raw, hard, count };
                assert_eq!(target.rewritten(), raw && !hard && count == 0);
                assert_eq!(Target::decode(&target.encode()), Some(target));
            }
        }
    }
    assert!(Target::decode(&[0; 8]).is_none());
    assert!(Target::decode(&[0; 10]).is_none());
    let mut unknown = Target { raw: false, hard: false, count: 0 }.encode();
    unknown[8] = 4;
    assert!(Target::decode(&unknown).is_none());
}

#[test]
fn owner_baselines_preserve_nonzero_counts_and_owner_extremes() {
    for owner in [0, u32::MAX] {
        let members = vec![Member {
            owner: Some(owner),
            ..member(vec![Head {
                baseline: bald_elf_incr_cet_state::Target { count: u64::MAX, hard: true, raw: true },
                ..head(7, 1, 0, false)
            }])
        }];
        let bytes = encode(&members);
        assert_eq!(decode(&bytes), Some(members));
        for n in 0..bytes.len() {
            assert!(decode(&bytes[..n]).is_none());
        }
    }
}

#[test]
fn selected_binding_directory_roundtrips_and_rejects_duplicate_or_unsorted_indices() {
    use bald_elf_incr_endbr_codec::Binding;
    let mut members = vec![Member {
        bindings: vec![
            Binding { index: 3, address: 0, gnu_hidden: false },
            Binding { index: 9, address: u64::MAX, gnu_hidden: true },
        ],
        ..member(Vec::new())
    }];
    assert_eq!(decode(&encode(&members)), Some(members.clone()));
    let mut invalid = encode(&members);
    let flag = invalid.len() - 9; // Last binding's flag precedes the empty reference count.
    invalid[flag] = 2;
    assert!(decode(&invalid).is_none());
    members[0].bindings[1].index = 3;
    assert!(decode(&encode(&members)).is_none());
    members[0].bindings[1].index = 1;
    assert!(decode(&encode(&members)).is_none());
}
