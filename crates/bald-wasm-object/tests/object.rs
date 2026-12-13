use bald_wasm_object::object::{Chunk, ChunkMeta, Object, Reloc, SymbolIndex, TypeIndex};

#[test]
fn packed_metadata_and_zero_indices() {
    for exponent in 0..64 {
        let mut c = Chunk::new(&[], 0);
        c.alignment_and_flags = ChunkMeta::aligned(exponent, true).unwrap();
        assert!(!c.needs_table_or_got());
        c.alignment_and_flags.require_table_or_got();
        assert!(c.needs_table_or_got());
        assert_eq!(c.alignment(), exponent);
    }
    assert!(ChunkMeta::aligned(32, false).is_err());
    assert!(ChunkMeta::aligned(64, true).is_err());
    let mut r = Reloc { kind: 6, index: 0, offset: 0, addend: 0 };
    assert_eq!(r.type_index(), Some(TypeIndex(0)));
    assert_eq!(r.symbol_index(), None);
    r.kind = 9;
    assert_eq!(r.symbol_index(), Some(SymbolIndex(0)));
    assert_eq!(r.type_index(), None);
}

#[test]
fn explicit_export_names_keep_the_first_alias_even_for_sparse_indices() {
    for count in [2, 32] {
        let mut object = Object::default();
        object.exports.push(("first".into(), u32::MAX));
        object.exports.extend((0..count).map(|i| (i.to_string(), i)));
        object.exports.push(("second".into(), u32::MAX));
        assert_eq!(object.export_name(u32::MAX), Some("first"));
        assert_eq!(object.export_name(0), Some("0"));
        assert_eq!(object.export_name(count), None);
    }
}
