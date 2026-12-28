use bald_pe_msvc_inputs::pair::{Snapshot, Trailer};
use std::fs;

#[test]
fn selection_changes_keep_the_original_object_and_database() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("previous.iobj");
    for big in [false, true] {
        let mut bytes = [0x56; 56];
        if big {
            bytes[..4].copy_from_slice(&[0, 0, 0xff, 0xff]);
            bytes[12..28].copy_from_slice(&[
                0xc7, 0xa1, 0xba, 0xd1, 0xee, 0xba, 0xa9, 0x4b, 0xaf, 0x20, 0xfa, 0xf6, 0x6a, 0xa4, 0xdc, 0xb8,
            ]);
        }
        let tag = *b"BLTC2x64";
        let pair = Trailer::new(tag, &bytes, b"database", [1; 16]);
        assert!(Snapshot::mark(pair, &mut bytes[..7]).is_none());
        let mut private = bytes;
        let snapshot = Snapshot::mark(pair, &mut private).unwrap();
        assert_eq!(private[if big { 10 } else { 6 }], 1);
        assert!(!pair.matches_object(&private));
        fs::write(&path, private).unwrap();
        let original = snapshot.read(dir.path()).unwrap();
        assert_eq!(original, bytes);
        assert!(pair.matches_object(&original));
        let updated = pair.with_object(&original, [2; 16]);
        assert!(updated == Trailer::new(tag, &bytes, b"database", [2; 16]));
        private[31] ^= 1;
        fs::write(&path, private).unwrap();
        assert!(!pair.matches_object(&snapshot.read(dir.path()).unwrap()));
    }
}

#[test]
fn rejects_partial_changed_and_incompatible_pairs() {
    let dir = tempfile::tempdir().unwrap();
    let object = dir.path().join("out.iobj");
    let db = dir.path().join("out.ipdb");
    let tag = *b"BLTC2x64";
    let trailer = Trailer::new(tag, b"coff", b"database", [7; 16]);
    let mut bytes = [b"coff".as_slice(), trailer.bytes()].concat();
    let read = || Trailer::read(&object, &db, tag);
    fs::write(&object, &bytes).unwrap();
    assert!(read().is_none());
    fs::write(&db, b"database").unwrap();
    let (verified, code, data) = read().unwrap();
    assert_eq!(verified.selection(), [7; 16]);
    assert_eq!((code, data), (b"coff".to_vec(), b"database".to_vec()));
    assert!(Trailer::read(&object, &db, *b"BLTC1x64").is_none());
    fs::write(&db, b"databas!").unwrap();
    assert!(read().is_none());
    fs::write(&db, b"database").unwrap();
    for offset in [0, 4, 12, 20, 36, 52, bytes.len() - 1] {
        bytes[offset] ^= 1;
        fs::write(&object, &bytes).unwrap();
        assert!(read().is_none());
        bytes[offset] ^= 1;
    }
    fs::write(&object, b"coff").unwrap();
    assert!(read().is_none());
}

#[test]
fn profile_must_match_even_for_partial_recompilation() {
    let dir = tempfile::tempdir().unwrap();
    let object = dir.path().join("out.iobj");
    let db = dir.path().join("out.ipdb");
    let tag = *b"BLTC2x64";
    let pair = Trailer::new_profiled(tag, b"coff", b"db", [7; 16], Some([1; 16]));
    fs::write(&db, b"db").unwrap();
    fs::write(&object, [b"coff".as_slice(), pair.bytes()].concat()).unwrap();
    assert!(Trailer::read(&object, &db, tag).is_none());
    let read = |key| Trailer::read_profiled(&object, &db, tag, Some([key; 16]));
    assert!(read(1).unwrap().0 == pair);
    assert!(read(2).is_none());
    let rebound = pair.bind(Some([2; 16]), b"coff", [8; 16]);
    fs::write(&object, [b"coff".as_slice(), rebound.bytes()].concat()).unwrap();
    assert!(read(1).is_none());
    assert_eq!(read(2).unwrap().0.selection(), [8; 16]);
}
