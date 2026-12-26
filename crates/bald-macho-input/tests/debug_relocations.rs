use bald_binary_read::endian::{ByteOrder, Le};

/// One `__DWARF,__debug_info` section with a relocation to symbol 0, which
/// the empty symbol table does not have when `bad`.
fn object(bad: bool) -> Vec<u8> {
    let mut bytes = vec![0u8; 32 + 152 + 24];
    let words = [0xfeed_facf, 0x0100_000c, 0, 1, 2, 152 + 24, 0, 0, 0x19, 152];
    for (index, word) in words.into_iter().enumerate() {
        Le::put_at::<u32>(&mut bytes, index * 4, word);
    }
    Le::put_at::<u32>(&mut bytes, 32 + 64, 1);
    let section = 32 + 72;
    bytes[section..section + 12].copy_from_slice(b"__debug_info");
    bytes[section + 16..section + 23].copy_from_slice(b"__DWARF");
    let at = bytes.len() as u32;
    Le::put_at::<u64>(&mut bytes, section + 40, 8);
    for (offset, word) in [(48, at), (56, at + 8), (60, 1)] {
        Le::put_at::<u32>(&mut bytes, section + offset, word);
    }
    let symtab = 32 + 152;
    for (index, word) in [2, 24, at + 16, 1, at + 32, 1].into_iter().enumerate() {
        Le::put_at::<u32>(&mut bytes, symtab + index * 4, word);
    }
    bytes.extend([0; 8]);
    // An external 8-byte UNSIGNED relocation at 0.
    bytes.extend(0u32.to_le_bytes());
    bytes.extend((u32::from(bad) | 3 << 25 | 1 << 27).to_le_bytes());
    bytes.extend([0; 17]);
    bytes
}

#[test]
fn only_a_partial_link_reads_and_checks_the_relocations_of_debug_information() {
    let good = object(false);
    let mut parsed = bald_macho_input::parse_bytes("a.o".into(), &good).unwrap();
    assert!(parsed.sections[0].relocs.is_empty());
    parsed.read_debug_relocations().unwrap();
    assert_eq!(parsed.sections[0].relocs.len(), 1);
    let bad = object(true);
    let mut parsed = bald_macho_input::parse_bytes("b.o".into(), &bad).unwrap();
    let error = parsed.read_debug_relocations().unwrap_err().to_string();
    assert!(error.contains("symbol index 1 out of range"), "{error}");
}
