use bald_macho_patch_snapshot::{
    AtomRecord, DebugMap, DebugName, FileRecord, MemberKind, MemberRecord, ObjectRecord, SectionRecord, Snapshot,
    loading, providers,
};

#[test]
fn snapshots_round_trip_and_reject_truncation() {
    let snapshot = Snapshot {
        uuid: [7; 16],
        generation: [11; 16],
        unsigned_hashes: Vec::new(),
        direct_files: vec![Some(0), None],
        debug_map: DebugMap { image: [7; 16], names: vec![DebugName { at: 0x41, whole: 1, path: 2 }] },
        files: vec![FileRecord {
            path: "lib.rlib".into(),
            archive: true,
            members: vec![
                MemberRecord {
                    name: "a.o".into(),
                    content: 8,
                    loading: loading::Loading::UNKNOWN,
                    providers: providers::Providers::default(),
                    kind: MemberKind::Linked(ObjectRecord {
                        structure: std::num::NonZeroU64::new(1),
                        sections: vec![SectionRecord {
                            content: 2,
                            windows: 3,
                            patchable: true,
                            atoms: vec![AtomRecord { start: 4, size: 5, output: 6 }],
                        }],
                    }),
                },
                MemberRecord {
                    name: "lib.rmeta".into(),
                    content: 10,
                    loading: loading::Loading::UNKNOWN,
                    providers: providers::Providers::Many(vec![1, 2, 5]),
                    kind: MemberKind::Unlinked { symbols: 9 },
                },
            ],
        }],
    };
    assert_eq!(snapshot.encode(), include_bytes!("fixtures/snapshot.bin"));
    let mut unsigned = Snapshot::decode(&snapshot.encode()).unwrap();
    unsigned.unsigned_hashes = vec![[3; 32], [4; 32]];
    for bytes in [snapshot.encode(), unsigned.encode()] {
        assert_eq!(Snapshot::decode(&bytes).unwrap().encode(), bytes);
        // Truncated or flipped snapshots are refused.
        for cut in 0..bytes.len() {
            assert!(Snapshot::decode(&bytes[..cut]).is_none());
            let mut flipped = bytes.clone();
            flipped[cut] ^= 1;
            assert!(Snapshot::decode(&flipped).is_none());
        }
    }
}
