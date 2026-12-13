use bald_binary_read::endian::{ByteOrder, Le};
use bald_macho_input::{SymbolName, parse_bytes};
use bald_macho_names::NameTable;
use bald_macho_types::{CPU_TYPE_ARM64, LC_SYMTAB, MH_MAGIC_64, MH_OBJECT, N_EXT};
use bald_name_table::hash_bytes as name_hash;

#[test]
fn parsed_hashes_match_raw_names_and_the_interner() {
    // Offset zero always names the empty string, even with a nonzero first
    // byte. Include duplicate and non-UTF-8 names as well.
    let strings = b"X_alpha\0_\xff\0";
    let string_start = 56 + 4 * 16;
    let mut bytes = vec![0u8; string_start + strings.len()];
    for (offset, value) in [
        (0, MH_MAGIC_64),
        (4, CPU_TYPE_ARM64 as u32),
        (12, MH_OBJECT),
        (16, 1),
        (20, 24),
        (32, LC_SYMTAB),
        (36, 24),
        (40, 56),
        (44, 4),
        (48, string_start as u32),
        (52, strings.len() as u32),
    ] {
        Le::put_at::<u32>(&mut bytes, offset, value);
    }
    for (i, name) in [0u32, 1, 8, 1].into_iter().enumerate() {
        let offset = 56 + i * 16;
        Le::put_at::<u32>(&mut bytes, offset, name);
        bytes[offset + 4] = N_EXT;
    }
    bytes[string_start..].copy_from_slice(strings);
    let mut object = parse_bytes("names.o".into(), &bytes).unwrap();
    let mut names = NameTable::default();
    assert_eq!(size_of::<SymbolName<'_>>(), size_of::<(&[u8], u64)>());
    for symbol in &object.symbols {
        let spelling = object.sym_name_hashed(symbol);
        let (name, hash) = (spelling.bytes(), spelling.raw_hash());
        assert_eq!(hash, name_hash(name));
        let id = names.intern_hashed_unchecked(spelling);
        assert_eq!(names.get(id).as_ptr(), name.as_ptr());
        assert_eq!(id, names.intern_unchecked(name));
        let copied = *symbol;
        assert_eq!(object.sym_name_hashed(&copied), spelling);
    }
    assert_eq!(names.len(), 3);
    // Synthetic records have no parsed metadata slot.
    object.symbols.push(object.symbols[2]);
    assert_eq!(object.sym_name_hashed(object.symbols.last().unwrap()), SymbolName::new(b"_\xff"));

    // Both bulk and indexed lookup must honor a shorter parsed prefix.
    let bulk = object.symbol_names();
    assert_eq!(bulk.len(), object.symbols.len());
    for (index, &symbol) in bulk.iter().enumerate() {
        let (name, hash) = (symbol.bytes(), symbol.raw_hash());
        assert_eq!(hash, name_hash(name));
        assert_eq!(object.symbol_hash(index), hash);
    }
}
