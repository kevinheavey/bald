use bald_wasm_incr_snapshot::{
    ChunkRecord, CodeRecord, FileKind, FileRecord, MemberKind, MemberRecord, ObjectRecord, Place, Snapshot,
};
use bald_wasm_incr_state::stamp::OutputStamp;

#[test]
fn snapshots_round_trip_and_reject_truncation() {
    let chunk = |content, place| ChunkRecord { content, place };
    let snapshot = Snapshot {
        output: OutputStamp::from_words([1, 2, 3, 4, 5]),
        code_offsets: true,
        customs: vec![1, 3],
        offsets: vec![bald_wasm_incr_state::offsets::Reference::from_words([1, 2, u64::MAX, 3, 4]).unwrap()],
        files: vec![
            FileRecord {
                path: "lib.a".into(),
                kind: FileKind::Archive,
                members: vec![
                    MemberRecord {
                        name: "a.o".into(),
                        content: 8,
                        kind: MemberKind::Linked(ObjectRecord {
                            structure: 1,
                            segments: bald_wasm_incr_state::segments::Plan::from_sorted(vec![
                                bald_wasm_incr_state::segments::Binding::from_wire(false, 0, 130),
                                bald_wasm_incr_state::segments::Binding::from_wire(true, 1, 131),
                            ])
                            .unwrap(),
                            code: vec![
                                CodeRecord {
                                    chunk: chunk(2, Place::At(6)),
                                    span: 24,
                                    relocations: 5,
                                    offsets: vec![1, 7],
                                },
                                CodeRecord {
                                    chunk: chunk(3, Place::Dead),
                                    span: 0,
                                    relocations: 0,
                                    offsets: Vec::new(),
                                },
                            ],
                            data: vec![chunk(4, Place::Fixed)],
                        }),
                    },
                    MemberRecord { name: "b.o".into(), content: 10, kind: MemberKind::Unlinked { definitions: 9 } },
                ],
            },
            FileRecord { path: "libc.so".into(), kind: FileKind::Opaque, members: Vec::new() },
        ],
    };
    let bytes = snapshot.encode();
    // The fixture is the snapshot without its checksum of what follows the stamp.
    let (body, _) = bytes.split_last_chunk::<8>().unwrap();
    assert_eq!(body, include_bytes!("fixtures/snapshot.bin"));
    let decoded = Snapshot::decode(&bytes).unwrap();
    assert!(decoded.code_offsets);
    assert_eq!(decoded.encode(), bytes);
    let resealed = |edit: &dyn Fn(&mut Vec<u8>)| {
        let mut body = body.to_vec();
        edit(&mut body);
        let (prefix, payload) = body.split_first_chunk::<48>().unwrap();
        let mut out = bald_cache_codec::Checksum::new(prefix);
        out.bytes(payload);
        out.seal()
    };
    assert!(Snapshot::decode(&resealed(&|b| b[48] = 2)).is_none());
    assert!(!Snapshot::decode(&resealed(&|b| b[48] = 0)).unwrap().code_offsets);
    // A changed bit past the stamp is caught; the stamp is checked elsewhere.
    for at in 48..bytes.len() {
        let mut flipped = bytes.clone();
        flipped[at] ^= 4;
        assert!(Snapshot::decode(&flipped).is_none(), "byte {at}");
    }
    for cut in 0..bytes.len() {
        assert!(Snapshot::decode(&bytes[..cut]).is_none());
    }
}
