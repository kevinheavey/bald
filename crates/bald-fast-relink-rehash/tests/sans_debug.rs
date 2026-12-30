//! Objects hashed without their debug sections, which concerns the whole process.
#![cfg(target_os = "linux")]
use bald_fast_relink_plan::input::FileCheck;
use bald_fast_relink_rehash::unchanged;
use bald_input_cache_patch::NoteFields;
use bald_input_fingerprint::{hash_macho_objects_sans_debug, probe_hash};

/// A 64-bit Mach-O object of a code and a debug section.
fn object(text: &[u8], debug: &[u8]) -> Vec<u8> {
    let commands = 72 + 2 * 80;
    let words = |bytes: &mut Vec<u8>, words: &[u32]| words.iter().for_each(|w| bytes.extend(w.to_le_bytes()));
    let mut bytes = Vec::new();
    words(&mut bytes, &[0xfeed_facf, 0x0100_000c, 0, 1, 1, commands, 0x2000, 0, 0x19, commands]);
    bytes.extend([0; 56]);
    words(&mut bytes, &[2, 0]);
    let mut offset = 32 + commands;
    for (name, segment, data, flags) in
        [("__text", "__TEXT", text, 0x8000_0400), ("__debug_line", "__DWARF", debug, 0x0200_0000u32)]
    {
        let mut header = [0; 80];
        header[..name.len()].copy_from_slice(name.as_bytes());
        header[16..16 + segment.len()].copy_from_slice(segment.as_bytes());
        header[40..48].copy_from_slice(&(data.len() as u64).to_le_bytes());
        header[48..52].copy_from_slice(&offset.to_le_bytes());
        header[64..68].copy_from_slice(&flags.to_le_bytes());
        bytes.extend(header);
        offset += data.len() as u32;
    }
    bytes.extend(text);
    bytes.extend(debug);
    bytes
}

#[test]
fn small_objects_are_compared_without_their_debug_sections() {
    hash_macho_objects_sans_debug(true);
    let dir = tempfile::tempdir().unwrap();
    let same = |name: &str, recorded: &[u8], now: &[u8]| {
        let path = dir.path().join(name);
        std::fs::write(&path, now).unwrap();
        let disk_path = path.to_str().unwrap();
        let check = FileCheck {
            cache_path: name,
            path: name,
            disk_path: disk_path.into(),
            renamed: true,
            size: recorded.len() as u64,
            mtime_ns: 1,
            stamp: 1,
            chash: probe_hash(recorded),
            fields: NoteFields::at_record(0).unwrap(),
            path_field_off: 0,
        };
        unchanged(&check, None).is_some()
    };
    let recorded = object(b"code", b"old lines");
    assert!(same("same.o", &recorded, &recorded));
    assert!(same("lines.o", &recorded, &object(b"code", b"new lines")));
    assert!(!same("code.o", &recorded, &object(b"edit", b"old lines")));
    assert!(!same("longer.o", &recorded, &object(b"code", b"more old lines")));
    // What isn't an object is hashed whole.
    assert!(same("same.txt", b"some text", b"some text"));
    assert!(!same("text.txt", b"some text", b"some test"));
    // An archive's hash is that of its members, and one that does not fit the storage is mapped.
    assert!(!same("lib.a", b"!<arch>\n", b"!<arch>\n"));
    let fits = |lines: usize| object(b"code", &vec![7; lines - recorded.len() + b"old lines".len()]);
    assert!(same("fits.o", &fits(256 << 10), &fits(256 << 10)));
    assert!(!same("large.o", &fits((256 << 10) + 1), &fits((256 << 10) + 1)));
}
