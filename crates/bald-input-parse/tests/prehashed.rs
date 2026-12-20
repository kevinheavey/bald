use bald_binary_read::endian::{ByteOrder, Le};
mod support;

use bald_input_parse::{parse_object, parse_object_prehashed};
use bald_input_scan::scan_elf_member;
use bald_input_storage::LinkStorage;
use bald_test_support_elf_images::lto_opts_object;
use support::{put16, put32, put64};

#[test]
fn scanned_native_globals_are_reused() {
    let storage = LinkStorage::new();
    let bytes = lto_opts_object(false);
    let scan = bald_test_support_par::par(|par| scan_elf_member(par, &storage, "native.o", &bytes)).unwrap();
    assert!(!scan.is_lto());
    assert_eq!(scan.symbols.metadata().len(), 1);
    let parsed = bald_test_support_par::par(|par| {
        parse_object_prehashed(par, &storage, "native.o", &bytes, scan.symbols.metadata())
    })
    .unwrap();
    assert!(std::ptr::eq(parsed.gsym_meta, scan.symbols.metadata()));
}

#[test]
fn prehashed_globals_do_not_hide_slim_lto() {
    let storage = LinkStorage::new();
    let bytes = lto_opts_object(true);
    let scan = bald_test_support_par::par(|par| scan_elf_member(par, &storage, "slim.o", &bytes)).unwrap();
    assert!(scan.is_lto());
    for result in [
        bald_test_support_par::par(|par| parse_object(par, &storage, "slim.o", &bytes)),
        bald_test_support_par::par(|par| {
            parse_object_prehashed(par, &storage, "slim.o", &bytes, scan.symbols.metadata())
        }),
    ] {
        let error = result.err().expect("slim LTO must be rejected");
        assert!(format!("{error:#}").contains("slim LTO"), "{error:#}");
    }
}

#[test]
fn empty_symbol_string_tables_preserve_unnamed_symbols() {
    // ELF permits an empty string table: offset zero still names no string,
    // while every nonzero offset is invalid. Include a local section symbol
    // so a full parse must preserve the section identity used by relocations.
    for global in [false, true] {
        let mut bytes = lto_opts_object(false);
        put64(&mut bytes, 64 + 2 * 64 + 32, 0);
        let symbol_header = 64 + 3 * 64;
        let symbols_at = Le::get_at::<u64>(&bytes, symbol_header + 24) as usize;
        put32(&mut bytes, symbols_at + 24, 0);
        if !global {
            bytes[symbols_at + 28] = 3; // STB_LOCAL, STT_SECTION.
            put16(&mut bytes, symbols_at + 30, 4);
            put32(&mut bytes, 64 + 3 * 64 + 44, 2);
        }
        for name_offset in [0, 1, u32::MAX] {
            put32(&mut bytes, symbols_at + 24, name_offset);
            let storage = LinkStorage::new();
            let parsed = bald_test_support_par::par(|par| parse_object(par, &storage, "empty.o", &bytes));
            let scan = bald_test_support_par::par(|par| scan_elf_member(par, &storage, "empty.o", &bytes));
            if name_offset == 0 {
                let parsed = parsed.unwrap();
                assert_eq!(parsed.symbols.len(), 2);
                let section = parsed.symbols[1].st_shndx;
                assert_eq!(section, if global { 0xfff1 } else { 4 });
                let scan = scan.unwrap();
                let prehashed = bald_test_support_par::par(|par| {
                    parse_object_prehashed(par, &storage, "empty.o", &bytes, scan.symbols.metadata())
                })
                .unwrap();
                assert_eq!(prehashed.symbols.len(), 2);
            } else {
                assert!(parsed.is_err(), "accepted offset {name_offset}");
                if global {
                    assert!(scan.is_err(), "archive scan accepted offset {name_offset}");
                }
            }
        }
    }
}

#[test]
fn identifier_prefix_summary_includes_lazy_metadata_names() {
    for (offset, prefix, absent) in [(1, b'a', b'z'), (11, b'm', b'a'), (19, b'z', b'm')] {
        let mut bytes = lto_opts_object(false);
        bytes[384 + offset] = prefix; // Rename a STRTAB or SYMTAB without changing its type.
        let storage = LinkStorage::new();
        let scanned = bald_test_support_par::par(|par| scan_elf_member(par, &storage, "prefix.o", &bytes)).unwrap();
        for parsed in [
            bald_test_support_par::par(|par| parse_object(par, &storage, "prefix.o", &bytes)).unwrap(),
            bald_test_support_par::par(|par| {
                parse_object_prehashed(par, &storage, "prefix.o", &bytes, scanned.symbols.metadata())
            })
            .unwrap(),
        ] {
            assert!(parsed.section_features.may_have_identifier(&[prefix]));
            assert!(!parsed.section_features.may_have_identifier(&[absent]));
        }
    }
}

#[test]
fn relocatable_lto_permission_is_scoped_to_one_link() {
    let bytes = lto_opts_object(true);
    let partial = LinkStorage::new();
    assert!(bald_test_support_par::par(|par| parse_object(par, &partial, "slim.o", &bytes)).is_err());
    partial.allow_relocatable_lto();
    let scan = bald_test_support_par::par(|par| scan_elf_member(par, &partial, "slim.o", &bytes)).unwrap();
    assert!(bald_test_support_par::par(|par| parse_object(par, &partial, "slim.o", &bytes)).is_ok());
    assert!(
        bald_test_support_par::par(|par| parse_object_prehashed(
            par,
            &partial,
            "slim.o",
            &bytes,
            scan.symbols.metadata()
        ))
        .is_ok()
    );
    let executable = LinkStorage::new();
    assert!(bald_test_support_par::par(|par| parse_object(par, &executable, "slim.o", &bytes)).is_err());
}

#[test]
fn stateless_section_hints_receive_the_link_mode_without_changing_header_facts() {
    fn hint(shdr: &bald_elf_abi::Shdr, name: &[u8], machine: u16, object: &str, keep_text_prefix: bool) -> u32 {
        let sh_type = shdr.sh_type;
        assert_eq!(sh_type, bald_elf_types::SHT_PROGBITS);
        assert_eq!(name, b".text");
        assert_eq!(machine, bald_elf_types::EM_X86_64);
        assert_eq!(object, "hint.o");
        1 + u32::from(keep_text_prefix)
    }
    let mut bytes = lto_opts_object(false);
    bytes[411..417].copy_from_slice(b".text\0");
    put32(&mut bytes, 64 + 4 * 64, 27);
    put64(&mut bytes, 64 + 4 * 64 + 8, bald_elf_types::SHF_ALLOC | bald_elf_types::SHF_EXECINSTR);
    let unhinted = LinkStorage::new();
    let full = bald_test_support_par::par(|par| parse_object(par, &unhinted, "hint.o", &bytes)).unwrap();
    assert!(full.place_hints.is_empty());
    for keep_text_prefix in [false, true] {
        let storage = LinkStorage::new();
        storage.hint_sections(keep_text_prefix, hint);
        let parsed = bald_test_support_par::par(|par| parse_object(par, &storage, "hint.o", &bytes)).unwrap();
        assert_eq!(parsed.place_hints.len(), parsed.sections.len());
        assert_eq!(parsed.place_hints[4], 1 + u32::from(keep_text_prefix));
        assert!(parsed.place_hints[..4].iter().all(|&hint| hint == 0));
        for (hinted, original) in parsed.sec_class.iter().zip(full.sec_class) {
            assert_eq!(hinted.alloc(), original.alloc());
            assert_eq!(hinted.named(), original.named());
            assert_eq!(hinted.copied(), original.copied());
        }
    }
}

#[test]
fn archive_aliases_keep_weak_definitions_and_skip_common_and_undefined_symbols() {
    use bald_elf_types::{SHN_COMMON, STB_WEAK};
    let bytes = bald_test_support_elf_images::object_bytes(&[
        (b"strong@@V", false),
        (b"weak@@V", false),
        (b"undefined@@V", true),
        (b"common@@V", false),
        (b"explicit@V", false),
        (b"base@part@@V", false),
    ]);
    let mut symbols;
    let storage = LinkStorage::new();
    let object = bald_test_support_par::par(|par| parse_object(par, &storage, "providers.o", &bytes)).unwrap();
    symbols = object.symbols.to_vec();
    symbols[2].st_info = STB_WEAK << 4;
    symbols[4].st_shndx = SHN_COMMON;
    object.symbols = &symbols;
    let definitions: Vec<_> =
        object.default_version_definitions().map(|(name, sym)| (name, sym.st_info >> 4 == STB_WEAK)).collect();
    assert_eq!(definitions, [(b"strong".as_slice(), false), (b"weak", true), (b"base@part", false)]);
}

#[test]
fn tls_comes_from_an_explicit_type_or_an_untyped_label_in_tls() {
    use bald_elf_types::{SHF_TLS, STB_GLOBAL, STT_OBJECT, STT_TLS};

    let bytes = bald_test_support_elf_images::object_bytes(&[
        (b"label", false),
        (b"object", false),
        (b"ref", true),
        (b"tls_ref", true),
    ]);
    let mut symbols;
    let mut sections;
    let storage = LinkStorage::new();
    let object = bald_test_support_par::par(|par| parse_object(par, &storage, "tls.o", &bytes)).unwrap();
    assert!(!object.symbol_is_tls(1));
    symbols = object.symbols.to_vec();
    symbols[2].st_info = STB_GLOBAL << 4 | STT_OBJECT;
    symbols[4].st_info = STB_GLOBAL << 4 | STT_TLS;
    sections = object.sections.to_vec();
    sections[1].sh_flags |= SHF_TLS;
    object.symbols = &symbols;
    object.sections = &sections;
    assert!(object.symbol_is_tls(1));
    assert!(!object.symbol_is_tls(2));
    assert!(!object.symbol_is_tls(3));
    assert!(object.symbol_is_tls(4));
}

#[test]
fn large_global_tables_keep_each_hash_with_its_symbol_and_handle_lld_renames() {
    // Uneven splits in both the global rows and the string table. Only
    // the last name carries a version, well past the first scan chunk.
    let names: Vec<_> = (0..16_385).map(|i| format!("symbol_{i:0256}")).collect();
    let mut rows: Vec<_> = names.iter().enumerate().map(|(i, name)| (name.as_bytes(), i % 2 != 0)).collect();
    for (last, versioned) in [(b"tail".as_slice(), false), (b"tail@V", true), (b"tail@@V", true)] {
        *rows.last_mut().unwrap() = (last, true);
        let bytes = bald_test_support_elf_images::object_bytes(&rows);
        for lld in [true, false] {
            let storage = LinkStorage::new();
            storage.validate_lld_inputs(lld);
            bald_test_support_par::par(|par| {
                let scan = scan_elf_member(par, &storage, "many.o", &bytes).unwrap();
                let keys = storage.name_hash().keys();
                let metadata = scan.symbols.metadata();
                for object in [
                    parse_object(par, &storage, "many.o", &bytes).unwrap(),
                    parse_object_prehashed(par, &storage, "many.o", &bytes, metadata).unwrap(),
                ] {
                    assert_eq!(object.versioned_globals, versioned);
                    assert_eq!(object.gsym_meta.len(), rows.len());
                    for (i, &(raw, _)) in rows.iter().enumerate() {
                        let sym = &object.symbols[object.first_global + i];
                        let name = if lld && raw == b"tail@@V" { b"tail".as_slice() } else { raw };
                        assert_eq!(object.sym_name(sym), name);
                        let expected = bald_input_name::c_str_hash2(keys, object.strtab, sym.st_name);
                        assert_eq!(object.sym_name_hashed2_at(keys, object.first_global + i), expected);
                    }
                }
            });
        }
    }
}
