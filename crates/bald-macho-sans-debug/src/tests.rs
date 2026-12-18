use super::hash;

/// A 64-bit object of one segment: `__TEXT,__text` and the three `__DWARF`
/// sections a compile unit's source path is read from. `name` is that
/// unit's `DW_AT_name`; `debug_tail` follows its strings.
fn object(text: &[u8], name: &str, debug_tail: &[u8]) -> Vec<u8> {
    let abbrev: &[u8] = &[1, 0x11, 0, 0x25, 0x0e, 3, 0x0e, 0x1b, 8, 0, 0, 0];
    let mut strings = b"producer\0".to_vec();
    strings.extend_from_slice(name.as_bytes());
    strings.push(0);
    strings.extend_from_slice(debug_tail);
    let mut body = 4u16.to_le_bytes().to_vec();
    body.extend_from_slice(&0u32.to_le_bytes());
    body.push(8);
    body.push(1);
    body.extend_from_slice(&0u32.to_le_bytes());
    body.extend_from_slice(&9u32.to_le_bytes());
    body.extend_from_slice(b"/src\0");
    let mut info = (body.len() as u32).to_le_bytes().to_vec();
    info.extend_from_slice(&body);
    let sections: [(&str, &str, &[u8]); 4] = [
        ("__text", "__TEXT", text),
        ("__debug_info", "__DWARF", &info),
        ("__debug_abbrev", "__DWARF", abbrev),
        ("__debug_str", "__DWARF", &strings),
    ];
    let commands = 72 + 80 * sections.len();
    let mut bytes = Vec::new();
    for word in [0xfeed_facf, 0x0100_000c, 0, 1, 1, commands as u32, 0x2000, 0] {
        bytes.extend_from_slice(&u32::to_le_bytes(word));
    }
    bytes.extend_from_slice(&0x19u32.to_le_bytes());
    bytes.extend_from_slice(&(commands as u32).to_le_bytes());
    bytes.extend_from_slice(&[0; 56]);
    bytes.extend_from_slice(&(sections.len() as u32).to_le_bytes());
    bytes.extend_from_slice(&0u32.to_le_bytes());
    let mut offset = 32 + commands;
    for (sectname, segname, data) in sections {
        let mut header = [0u8; 80];
        header[..sectname.len()].copy_from_slice(sectname.as_bytes());
        header[16..16 + segname.len()].copy_from_slice(segname.as_bytes());
        header[40..48].copy_from_slice(&(data.len() as u64).to_le_bytes());
        header[48..52].copy_from_slice(&(offset as u32).to_le_bytes());
        let flags: u32 = if segname == "__DWARF" { 0x0200_0000 } else { 0x8000_0400 };
        header[64..68].copy_from_slice(&flags.to_le_bytes());
        bytes.extend_from_slice(&header);
        offset += data.len();
    }
    for (_, _, data) in sections {
        bytes.extend_from_slice(data);
    }
    bytes
}

#[test]
fn debug_bytes_that_reach_no_image_leave_the_hash_alone() {
    let before = hash(&object(b"code", "owned.c", b"old types")).unwrap();
    assert_eq!(before, hash(&object(b"code", "owned.c", b"new types")).unwrap());
    // A debug section of another length moves no other byte here, but its
    // length is part of the hash.
    assert_ne!(before, hash(&object(b"code", "owned.c", b"newer types")).unwrap());
}

#[test]
fn code_and_the_debug_map_source_change_the_hash() {
    let before = hash(&object(b"code", "owned.c", b"types")).unwrap();
    assert_ne!(before, hash(&object(b"CODE", "owned.c", b"types")).unwrap());
    assert_ne!(before, hash(&object(b"code", "other.c", b"types")).unwrap());
}

#[test]
fn only_well_formed_objects_skip_their_debug_bytes() {
    let mut dylib = object(b"code", "owned.c", b"types");
    dylib[12] = 6;
    assert!(hash(&dylib).is_none());
    assert!(hash(b"!<arch>\n").is_none());
    let whole = object(b"code", "owned.c", b"types");
    // A section past the file's end is malformed: such an object is hashed whole.
    assert!(hash(&whole[..whole.len() - 1]).is_none());
}

#[test]
fn a_member_name_is_hashed_as_it_is() {
    let named = |name: &[u8], tail: &[u8]| {
        let mut member = name.to_vec();
        member.extend(object(b"code", "owned.c", tail));
        super::hash_named(&member, name.len()).unwrap()
    };
    let before = named(b"unit-a.o\0\0\0\0", b"old types");
    assert_eq!(before, named(b"unit-a.o\0\0\0\0", b"new types"));
    assert_ne!(before, named(b"unit-b.o\0\0\0\0", b"old types"));
    assert_ne!(before, hash(&object(b"code", "owned.c", b"old types")).unwrap());
}
