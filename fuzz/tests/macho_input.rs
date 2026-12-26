use bald_fuzz::macho_input::check_archive_names;
use bald_macho_input::{archive::scan_archive_symbols, parse_bytes};
use bald_macho_types::{CPU_TYPE_ARM64, LC_SYMTAB, MH_MAGIC_64, MH_OBJECT, N_EXT, N_INDR, N_UNDF};

#[test]
fn an_external_alias_defines_its_name_and_references_its_target_in_order() {
    let strings = b"\0_alias\0_target\0_other\0";
    let mut data = Vec::new();
    for word in
        [MH_MAGIC_64, CPU_TYPE_ARM64 as u32, 0, MH_OBJECT, 1, 24, 0, 0, LC_SYMTAB, 24, 56, 2, 88, strings.len() as u32]
    {
        data.extend_from_slice(&word.to_le_bytes());
    }
    for (name, kind, value) in [(1u32, N_INDR | N_EXT, 8u64), (16, N_UNDF | N_EXT, 0)] {
        data.extend_from_slice(&name.to_le_bytes());
        data.extend_from_slice(&[kind, 0, 0, 0]);
        data.extend_from_slice(&value.to_le_bytes());
    }
    data.extend_from_slice(strings);
    let object = parse_bytes("alias.o".into(), &data).unwrap();
    let summary = scan_archive_symbols("alias.o", &data).unwrap().unwrap();
    assert!(summary.defined.iter().map(|s| s.bytes()).eq([b"_alias".as_slice()]));
    assert!(summary.undefined.iter().map(|s| s.bytes()).eq([b"_target".as_slice(), b"_other"]));
    check_archive_names(&object, &summary);
}
