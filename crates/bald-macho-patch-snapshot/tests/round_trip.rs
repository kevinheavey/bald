use bald_macho_incr_slots_state::atom_slots::{AtomRecord, Atoms};
use bald_macho_patch_snapshot::{
    DebugMap, DebugName, FileRecord, MemberKind, MemberRecord, ObjectRecord, SectionRecord, Snapshot, loading,
    providers,
};

#[test]
fn snapshots_round_trip_and_reject_truncation() {
    let mut atoms = Atoms::default();
    atoms.push(AtomRecord { start: 4, size: 5, output: 6 });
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
                        sections: vec![SectionRecord { content: 2, windows: 3, patchable: true, atoms }],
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
        let mapped = |data: &[u8]| {
            let mut map = memmap2::MmapMut::map_anon(data.len()).unwrap();
            map.copy_from_slice(data);
            map.make_read_only().unwrap()
        };
        let mut saved = Snapshot::mapped(mapped(&bytes)).unwrap();
        assert_eq!(saved.encode(), bytes);
        let MemberKind::Linked(object) = &mut saved.files[0].members[0].kind else { panic!() };
        let atoms = &mut object.sections[0].atoms;
        let first = AtomRecord { start: 4, size: 5, output: 6 };
        let second = AtomRecord { start: 0x1234, size: 0, output: u64::MAX };
        assert_eq!(atoms.iter().collect::<Vec<_>>(), [first]);
        atoms.push(second);
        assert_eq!(atoms.iter().collect::<Vec<_>>(), [first, second]);
        assert_eq!(saved.encode(), Snapshot::decode(&saved.encode()).unwrap().encode());
        let mut corrupt = bytes.clone();
        corrupt[bytes.len() / 2] ^= 0x80;
        assert!(Snapshot::mapped(mapped(&corrupt)).is_none());
        // Truncated or flipped snapshots are refused.
        for cut in 0..bytes.len() {
            assert!(Snapshot::decode(&bytes[..cut]).is_none());
            let mut flipped = bytes.clone();
            flipped[cut] ^= 1;
            assert!(Snapshot::decode(&flipped).is_none());
        }
    }
}
