//! No function or segment is in two COMDAT groups. Another file could supply one of them, and then the other would lose its member.

use bald_wasm_binary::binary::{name, section, uint};
use bald_wasm_parse::parse;

/// Two functions, a data segment and a custom section (section 5), and groups with these members.
fn object(groups: &[&[[u8; 2]]]) -> Vec<u8> {
    let mut bytes = b"\0asm\x01\0\0\0".to_vec();
    section(&mut bytes, 1, &[1, 0x60, 0, 0]);
    let mut imports = vec![1];
    name(&mut imports, "env");
    name(&mut imports, "__linear_memory");
    imports.extend_from_slice(&[2, 0, 1]);
    section(&mut bytes, 2, &imports);
    section(&mut bytes, 3, &[2, 0, 0]);
    section(&mut bytes, 10, &[2, 2, 0, 0x0b, 2, 0, 0x0b]);
    section(&mut bytes, 11, &[1, 0, 0x41, 0, 0x0b, 1, 7]);
    section(&mut bytes, 0, &[1, b'c', 9]);
    let mut subsection = Vec::new();
    uint(&mut subsection, groups.len() as u32);
    for (group, members) in groups.iter().enumerate() {
        name(&mut subsection, &format!("g{group}"));
        subsection.push(0);
        uint(&mut subsection, members.len() as u32);
        subsection.extend(members.as_flattened());
    }
    let mut linking = Vec::new();
    name(&mut linking, "linking");
    uint(&mut linking, 2);
    section(&mut linking, 5, &[1, 2, b'.', b'd', 0, 0]);
    section(&mut linking, 7, &subsection);
    section(&mut bytes, 0, &linking);
    bytes
}

#[test]
fn functions_and_segments_have_one_group() {
    let [first, second, data, custom] = [[1, 0], [1, 1], [0, 0], [5, 5]];
    let bytes = object(&[&[first, data], &[second, custom], &[]]);
    let o = parse::parse("groups.o".into(), &bytes).unwrap();
    assert_eq!(o.comdats.iter().map(|g| g.entries.len()).collect::<Vec<_>>(), [2, 2, 0]);
    // wasm-ld links this.
    assert!(parse::parse("groups.o".into(), &object(&[&[custom], &[custom]])).is_ok());
    for member in [first, second, data] {
        for groups in
            [&[&[member][..], &[member]][..], &[&[first, data], &[second, custom], &[member]], &[&[member, member]]]
        {
            let error = format!("{:#}", parse::parse("groups.o".into(), &object(groups)).err().unwrap());
            assert!(error.contains("in two COMDAT groups"), "{member:?}: {error}");
        }
    }
}
