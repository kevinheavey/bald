//! The address of a segment in an object can be any constant expression, and means nothing to the link.

use bald_wasm_binary::binary::{name, section, uint};
use bald_wasm_parse::parse;

fn object(address: &[u8]) -> Vec<u8> {
    let mut bytes = b"\0asm\x01\0\0\0".to_vec();
    let mut imports = vec![2];
    name(&mut imports, "env");
    name(&mut imports, "__linear_memory");
    imports.extend_from_slice(&[2, 0, 1]);
    name(&mut imports, "env");
    name(&mut imports, "__memory_base");
    imports.extend_from_slice(&[3, 0x7f, 0]);
    section(&mut bytes, 2, &imports);
    section(&mut bytes, 11, &[&[1, 0][..], address, &[3, 7, 8, 9]].concat());
    let mut linking = Vec::new();
    name(&mut linking, "linking");
    uint(&mut linking, 2);
    section(&mut linking, 5, &[1, 2, b'.', b'd', 0, 0]);
    section(&mut bytes, 0, &linking);
    bytes
}

#[test]
fn any_constant_expression_is_an_address() {
    let sum = [0x41, 1, 0x41, 2, 0x6a, 0x0b];
    for address in [&[0x41, 0, 0x0b][..], &[0x41, 0x80, 0x80, 4, 0x0b], &[0x23, 0, 0x0b], &sum] {
        let bytes = object(address);
        let o = parse::parse("segment.o".into(), &bytes).unwrap_or_else(|e| panic!("{address:x?}: {e:#}"));
        assert_eq!(o.data.len(), 1);
        assert_eq!(o.data[0].bytes, [7, 8, 9], "{address:x?}");
    }
    for address in [&[0x41, 0][..], &[0x20, 0, 0x0b], &[0x41, 1, 0x41]] {
        assert!(parse::parse("segment.o".into(), &object(address)).is_err(), "{address:x?}");
    }
}
