use bald_binary_read::endian::{ByteOrder, Le};
use bald_llvm_assembly_symbols::assembly_symbols;
use bald_test_support_bitcode::bitcode_with_symtab;

// Serialized LLVM storage::Symbol flags, independent of the reader's constants.
const FB_UNDEFINED: u32 = 1 << 3;
const FB_GLOBAL: u32 = 1 << 10;

/// A symbol table of `(name, size of IRName, flags)`.
fn bitcode(symbols: &[(&str, u32, u32)]) -> Vec<u8> {
    let mut strings = Vec::new();
    let mut table = vec![0u8; 76];
    for (at, value) in [(0, 3), (16, 1), (28, 76), (32, symbols.len() as u32)] {
        Le::put_at(&mut table, at, value);
    }
    for &(name, ir_name, flags) in symbols {
        let at = table.len();
        table.resize(at + 24, 0);
        for (field, value) in [(0, strings.len() as u32), (4, name.len() as u32), (12, ir_name), (20, flags)] {
            Le::put_at(&mut table, at + field, value);
        }
        strings.extend_from_slice(name.as_bytes());
    }
    bitcode_with_symtab(&table, &strings)
}

#[test]
fn assembly_symbols_are_the_global_ones_without_an_ir_name() {
    let bitcode = bitcode(&[
        ("both", 4, FB_GLOBAL),
        ("both", 0, FB_GLOBAL | FB_UNDEFINED),
        ("alias", 0, FB_GLOBAL),
        ("local", 0, 0),
    ]);
    let expected: Vec<(&[u8], bool)> = vec![(b"both", false), (b"alias", true)];
    assert_eq!(assembly_symbols(&bitcode), expected);
}

#[test]
fn files_without_a_symbol_table_have_no_assembly_symbols() {
    assert!(assembly_symbols(b"BC\xc0\xde").is_empty());
    assert!(assembly_symbols(b"!<arch>\n").is_empty());
}
