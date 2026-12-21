use bald_elf_archive_patch::member_digests;
use bald_input_fingerprint::probe_hash;
use bald_input_name::NoteTime;
use bald_input_note::Note;

#[test]
fn reuse_requires_a_proved_whole_archive_and_the_exact_physical_member() {
    let n = bald_input_fingerprint::archive::LEAST;
    let mut bytes = b"!<arch>\n".to_vec();
    let mut header = [b' '; 60];
    header[..4].copy_from_slice(b"#1/4");
    header[48..58].copy_from_slice(format!("{n:<10}").as_bytes());
    header[58..].copy_from_slice(b"\x60\n");
    bytes.extend(header);
    bytes.extend(b"data");
    bytes.resize(68 + n, 17);
    let note = Note {
        path: "library.a".into(),
        data: &bytes,
        size: bytes.len() as u64,
        time: NoteTime { mtime_ns: 3, stamp: 4 },
        stable: true,
        racy: false,
        content_hash: Default::default(),
    };
    let hash = probe_hash(&bytes);
    let field = &bytes[68..];
    let get = member_digests(std::iter::once((&note, hash)));
    assert_eq!(get(field), Some(probe_hash(field)));
    assert_eq!(get(&field[4..]), None);
    assert_eq!(get(&field[..n - 1]), None);
    let copy = bytes.clone();
    assert_eq!(get(&copy[68..]), None);
    assert_eq!(get(&bytes), None);
    for (note, hash) in [
        (note.clone(), hash ^ 1),
        (note.clone(), bald_input_fingerprint::UNKNOWN_CONTENT_HASH),
        (Note { racy: true, ..note.clone() }, hash),
        (Note { size: 2, ..note.clone() }, hash),
    ] {
        assert_eq!(member_digests(std::iter::once((&note, hash)))(field), None);
    }
}
