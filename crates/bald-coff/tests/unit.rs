use bald_ar::ARCHIVE_MAGIC;
use bald_binary_read::endian::{ByteOrder, Le};
use bald_coff::{CoffObject, is_coff};
use bald_coff_archive::{Archive, IMPORT_NAME_EXPORTAS, IMPORT_NAME_UNDECORATE, IMPORT_TYPE_CODE, parse_short_import};
use bald_coff_directive_option::DirectiveOption;
use bald_coff_types::{
    IMAGE_COMDAT_SELECT_ANY, IMAGE_SCN_CNT_INITIALIZED_DATA, IMAGE_SCN_MEM_READ, IMAGE_SYM_CLASS_STATIC,
};
use bald_coff_types::{
    IMAGE_FILE_MACHINE_AMD64, IMAGE_SYM_CLASS_EXTERNAL, IMAGE_SYM_CLASS_SECTION, IMAGE_SYM_CLASS_WEAK_EXTERNAL,
    SYMBOL_SIZE, SymbolId,
};

fn object(size: usize, sections: u16, symbol_offset: u32, symbols: u32) -> Vec<u8> {
    let mut bytes = vec![0; size];
    Le::put_at::<u16>(&mut bytes, 0, IMAGE_FILE_MACHINE_AMD64);
    Le::put_at::<u16>(&mut bytes, 2, sections);
    Le::put_at::<u32>(&mut bytes, 8, symbol_offset);
    Le::put_at::<u32>(&mut bytes, 12, symbols);
    bytes
}

#[test]
fn codeview_types_choose_pch_records_before_local_records() {
    let pch = b"\x04\0\0\0pch".as_slice();
    let local = b"\x04\0\0\0local".as_slice();
    let signature = &pch[..4];
    for (first, second, expected) in [
        ((b".debug$P", pch), (b".debug$T", local), Some(pch)),
        ((b".debug$T", local), (b".debug$P", pch), Some(pch)),
        ((b".debug$P", signature), (b".debug$T", local), Some(local)),
        ((b".debug$T", local), (b".debug$P", &[][..]), Some(local)),
        ((b".debug$T", local), (b".debug$T", local), None),
        ((b".debug$P", pch), (b".debug$P", pch), None),
    ] {
        let mut bytes = object(100, 2, 0, 0);
        for (i, (name, data)) in [first, second].into_iter().enumerate() {
            let header = 20 + i * 40;
            let start = bytes.len() as u32;
            bytes[header..header + 8].copy_from_slice(name);
            Le::put_at(&mut bytes, header + 16, data.len() as u32);
            Le::put_at(&mut bytes, header + 20, start);
            bytes.extend_from_slice(data);
        }
        let obj = CoffObject::parse("types.obj", &bytes).unwrap();
        assert_eq!(obj.codeview_types().ok(), expected);
    }
}

fn archive_member(name: &str, body: &[u8], declared_size: usize) -> Vec<u8> {
    let mut header = [b' '; 60];
    header[..name.len()].copy_from_slice(name.as_bytes());
    let size = declared_size.to_string();
    header[48..48 + size.len()].copy_from_slice(size.as_bytes());
    header[58..60].copy_from_slice(b"`\n");
    let mut bytes = ARCHIVE_MAGIC.to_vec();
    bytes.extend_from_slice(&header);
    bytes.extend_from_slice(body);
    if body.len() & 1 != 0 {
        bytes.push(b'\n');
    }
    bytes
}

fn short_import(name_type: u16, names: &[u8]) -> Vec<u8> {
    let mut bytes = vec![0; 20 + names.len()];
    Le::put_at::<u16>(&mut bytes, 2, 0xffff);
    Le::put_at::<u16>(&mut bytes, 6, IMAGE_FILE_MACHINE_AMD64);
    Le::put_at::<u32>(&mut bytes, 12, names.len() as u32);
    Le::put_at::<u16>(&mut bytes, 18, IMPORT_TYPE_CODE | (name_type << 2));
    bytes[20..].copy_from_slice(names);
    bytes
}

#[test]
fn bigobj_keeps_wide_sections_auxiliary_records_and_borrowed_names() {
    let nsec = 70000;
    let symtab = 56 + nsec * 40;
    let long = b"long-bigobj-symbol\0";
    let mut bytes = vec![0; symtab + 5 * 20 + 4 + long.len()];
    Le::put_at::<u16>(&mut bytes, 2, 0xffff);
    Le::put_at::<u16>(&mut bytes, 4, 2);
    Le::put_at::<u16>(&mut bytes, 6, IMAGE_FILE_MACHINE_AMD64);
    bytes[12..28].copy_from_slice(&[
        0xc7, 0xa1, 0xba, 0xd1, 0xee, 0xba, 0xa9, 0x4b, 0xaf, 0x20, 0xfa, 0xf6, 0x6a, 0xa4, 0xdc, 0xb8,
    ]);
    Le::put_at::<u32>(&mut bytes, 44, nsec as u32);
    Le::put_at::<u32>(&mut bytes, 48, symtab as u32);
    Le::put_at::<u32>(&mut bytes, 52, 5);
    bytes[symtab..symtab + 5].copy_from_slice(b".text");
    Le::put_at::<u32>(&mut bytes, symtab + 12, nsec as u32);
    bytes[symtab + 18] = IMAGE_SYM_CLASS_STATIC;
    bytes[symtab + 19] = 1;
    bytes[symtab + 20 + 14] = IMAGE_COMDAT_SELECT_ANY;
    Le::put_at::<u32>(&mut bytes, symtab + 40 + 4, 4);
    Le::put_at::<u32>(&mut bytes, symtab + 40 + 12, nsec as u32);
    bytes[symtab + 40 + 18] = IMAGE_SYM_CLASS_EXTERNAL;
    bytes[symtab + 60..symtab + 64].copy_from_slice(b"weak");
    bytes[symtab + 60 + 18] = IMAGE_SYM_CLASS_WEAK_EXTERNAL;
    bytes[symtab + 60 + 19] = 1;
    Le::put_at::<u32>(&mut bytes, symtab + 80, 2);
    Le::put_at::<u32>(&mut bytes, symtab + 100, (4 + long.len()) as u32);
    bytes[symtab + 104..].copy_from_slice(long);
    assert!(is_coff(&bytes));
    let object = CoffObject::parse("big", &bytes).unwrap();
    assert_eq!(object.header.number_of_sections, 70000);
    assert_eq!(object.symbols.at(2).section_number, 70000);
    assert_eq!(object.first_aux_record(0).unwrap().len(), 20);
    assert_eq!(object.weak_fallback_index(SymbolId::from_u32(3)), Some(SymbolId::from_u32(2)));
    assert_eq!(object.symbol_name_at(SymbolId::from_u32(2)), &long[..long.len() - 1]);
    assert_eq!(object.symbol_name_at(SymbolId::from_u32(3)), b"weak");
    let archive = archive_member("big.obj/", &bytes, bytes.len());
    assert!(matches!(
        bald_test_support_par::par(|par| Archive::parse(par, &archive)).unwrap().members[0].1,
        bald_coff_archive::Member::Coff(_)
    ));
    for end in [28, 55, symtab, symtab + 99] {
        assert!(CoffObject::parse("truncated", &bytes[..end]).is_err());
    }
    Le::put_at::<u16>(&mut bytes, 4, 3);
    assert!(CoffObject::parse("version", &bytes).is_err());
}

#[test]
fn long_section_names_take_decimal_and_base64_offsets() {
    let names = b"\0\0\0\0.text$a_long_name\0";
    for raw in [b"/4\0\0\0\0\0\0", b"//AAAAAE"] {
        let mut bytes = object(60 + names.len(), 1, 60, 0);
        bytes[20..28].copy_from_slice(raw);
        bytes[60..].copy_from_slice(names);
        Le::put_at::<u32>(&mut bytes, 60, names.len() as u32);
        let object = CoffObject::parse("long.obj", &bytes).unwrap();
        assert_eq!(object.section_name_at(0), b".text$a_long_name");
        assert_eq!(object.section_name(&object.sections[0]), b".text$a_long_name");
    }
}

#[test]
fn long_section_names_are_found_among_short_ones() {
    for long in 0u32..1 << 7 {
        let symtab = 20 + 7 * 40;
        let mut bytes = object(symtab + 4 + 7 * 10, 7, symtab as u32, 0);
        Le::put_at::<u32>(&mut bytes, symtab, 4 + 7 * 10);
        let names: Vec<_> =
            (0..7).map(|i| if long >> i & 1 != 0 { format!("section_{i}") } else { format!("s{i}") }).collect();
        for (i, name) in names.iter().enumerate() {
            let at = 4 + i * 10;
            bytes[symtab + at..][..name.len()].copy_from_slice(name.as_bytes());
            let raw = if name.len() > 8 { format!("/{at}") } else { name.clone() };
            bytes[20 + i * 40..][..8].fill(0);
            bytes[20 + i * 40..][..raw.len()].copy_from_slice(raw.as_bytes());
        }
        let object = CoffObject::parse("mixed.obj", &bytes).unwrap();
        for (i, name) in names.iter().enumerate() {
            assert_eq!(object.section_name_at(i), name.as_bytes());
        }
    }
}

#[test]
fn rejects_truncated_relocation_table() {
    let mut bytes = object(60, 1, 0, 0);
    Le::put_at::<u32>(&mut bytes, 20 + 24, 60);
    Le::put_at::<u16>(&mut bytes, 20 + 32, 1);
    let error = CoffObject::parse("bad.obj", &bytes).err().unwrap().to_string();
    assert!(error.contains("relocation table"), "{error}");
}

#[test]
fn initialized_data_without_a_file_pointer_is_virtual() {
    let mut bytes = object(60, 1, 0, 0);
    Le::put_at::<u32>(&mut bytes, 20 + 16, 4);
    Le::put_at::<u32>(&mut bytes, 20 + 36, IMAGE_SCN_CNT_INITIALIZED_DATA);
    let object = CoffObject::parse("virtual.obj", &bytes).unwrap();
    assert_eq!({ object.sections[0].size_of_raw_data }, 4);
    assert!(object.section_data(&object.sections[0]).is_empty());
}

#[test]
fn rejects_aux_records_past_declared_symbol_count() {
    let mut bytes = object(42, 0, 20, 1);
    bytes[20] = b'x';
    bytes[20 + 17] = 1;
    Le::put_at::<u32>(&mut bytes, 38, 4);
    let error = CoffObject::parse("bad.obj", &bytes).err().unwrap().to_string();
    assert!(error.contains("auxiliary records"), "{error}");
}

#[test]
fn accepts_cvtres_empty_string_table_but_rejects_names_in_it() {
    let mut bytes = object(42, 0, 20, 1);
    bytes[20] = b'x';
    CoffObject::parse("resource.obj", &bytes).unwrap();
    bytes[20] = 0;
    Le::put_at::<u32>(&mut bytes, 24, 4);
    let error = CoffObject::parse("bad.obj", &bytes).err().unwrap().to_string();
    assert!(error.contains("string-table offset"), "{error}");
}

#[test]
fn symbol_names_borrow_input_bytes_after_decoded_object_is_dropped() {
    let long = b"a_long_external_symbol_name\0";
    let mut bytes = object(20 + 3 * SYMBOL_SIZE + 4 + long.len(), 0, 20, 3);
    bytes[20..28].copy_from_slice(b"inline\0\0");
    bytes[20 + SYMBOL_SIZE..28 + SYMBOL_SIZE].copy_from_slice(b"eightchr");
    Le::put_at::<u32>(&mut bytes, 20 + 2 * SYMBOL_SIZE + 4, 4);
    Le::put_at::<u32>(&mut bytes, 20 + 3 * SYMBOL_SIZE, (4 + long.len()) as u32);
    bytes[24 + 3 * SYMBOL_SIZE..].copy_from_slice(long);
    let names = {
        let object = CoffObject::parse("names.obj", &bytes).unwrap();
        (0..3)
            .map(|i| {
                let name = object.symbol_name_at(SymbolId::from_usize_unchecked(i));
                assert_eq!(name, object.symbol_name(&object.symbols.at(i)));
                name
            })
            .collect::<Vec<_>>()
    };
    assert_eq!(names, [b"inline".as_slice(), b"eightchr", &long[..long.len() - 1]]);
}

#[test]
fn rejects_symbol_name_outside_declared_string_table() {
    let mut bytes = object(42, 0, 20, 1);
    Le::put_at::<u32>(&mut bytes, 20 + 4, 99);
    Le::put_at::<u32>(&mut bytes, 38, 4);
    let error = CoffObject::parse("bad.obj", &bytes).err().unwrap().to_string();
    assert!(error.contains("string-table offset"), "{error}");
}

#[test]
fn rejects_symbol_name_after_last_string_terminator() {
    let mut bytes = object(45, 0, 20, 1);
    Le::put_at::<u32>(&mut bytes, 20 + 4, 6);
    Le::put_at::<u32>(&mut bytes, 38, 7);
    bytes[42..45].copy_from_slice(b"a\0x");
    let error = CoffObject::parse("bad.obj", &bytes).err().unwrap().to_string();
    assert!(error.contains("not NUL-terminated"), "{error}");
}

#[test]
fn caches_directives_with_quoted_values() {
    let options = b"/include:anchor /FAILIFMISMATCH:\"kind=a value\" -export:kept";
    let mut bytes = object(60 + options.len(), 1, 0, 0);
    bytes[20..28].copy_from_slice(b".drectve");
    Le::put_at::<u32>(&mut bytes, 20 + 16, options.len() as u32);
    Le::put_at::<u32>(&mut bytes, 20 + 20, 60);
    Le::put_at::<u32>(&mut bytes, 20 + 36, IMAGE_SCN_CNT_INITIALIZED_DATA | IMAGE_SCN_MEM_READ);
    bytes[60..].copy_from_slice(options);

    let mut object = CoffObject::parse("directives.obj", &bytes).unwrap();
    assert_eq!(object.directives().len(), 3);
    assert_eq!(object.directive_values(DirectiveOption::Include).collect::<Vec<_>>(), [b"anchor".as_slice()]);
    assert_eq!(
        object.directive_values(DirectiveOption::FailIfMismatch).collect::<Vec<_>>(),
        [b"kind=a value".as_slice()]
    );
    assert!(object.has_non_gnu_directives());
    object.retain_gnu_directives();
    assert!(!object.has_non_gnu_directives());
    assert_eq!(object.directives().collect::<Vec<_>>(), [(b"export".as_slice(), Some(b"kept".as_slice()))]);
    assert_eq!(object.raw_directives().next(), Some(options.as_slice()));
}

/// A symbol can declare a section with the name of the real one. It has no text.
#[test]
fn the_last_absolute_feature_symbol_counts() {
    let feature = |section: i16, value: u32| (b"@feat.00", section, value);
    for (symbols, expected) in [
        (&[][..], 0),
        (&[feature(-1, 0x11)][..], 0x11),
        (&[feature(-1, 0x4800), feature(-1, 0x11)][..], 0x11),
        (&[feature(-1, 0x11), feature(1, 0x800)][..], 0x11),
        (&[(b"@comp.id", -1, 0x800)][..], 0),
    ] {
        let mut bytes = object(60, 1, 60, symbols.len() as u32);
        for &(name, section, value) in symbols {
            bytes.extend(name);
            bytes.extend(value.to_le_bytes());
            bytes.extend(section.to_le_bytes());
            bytes.extend([0, 0, IMAGE_SYM_CLASS_STATIC, 0]);
        }
        bytes.extend(4u32.to_le_bytes());
        assert_eq!(CoffObject::parse("a.obj", &bytes).unwrap().features(), expected);
    }
}

#[test]
fn a_declared_directive_section_hides_no_options() {
    let options = b"/include:anchor";
    let symbol = 60 + options.len();
    let mut bytes = object(symbol + 22, 1, symbol as u32, 1);
    bytes[20..28].copy_from_slice(b".drectve");
    Le::put_at::<u32>(&mut bytes, 20 + 16, options.len() as u32);
    Le::put_at::<u32>(&mut bytes, 20 + 20, 60);
    bytes[60..symbol].copy_from_slice(options);
    bytes[symbol..symbol + 8].copy_from_slice(b".drectve");
    bytes[symbol + 16] = IMAGE_SYM_CLASS_SECTION;
    Le::put_at::<u32>(&mut bytes, symbol + 18, 4);

    let object = CoffObject::parse("directives.obj", &bytes).unwrap();
    assert_eq!(object.sections.len(), 2);
    assert_eq!(object.directives().collect::<Vec<_>>(), [(b"include".as_slice(), Some(b"anchor".as_slice()))]);
}

#[test]
fn rejects_truncated_archive_member() {
    let bytes = archive_member("one/", b"short", 10);
    let error = bald_test_support_par::par(|par| Archive::parse(par, &bytes)).err().unwrap().to_string();
    assert!(error.contains("extends past end"), "{error}");
}

#[test]
fn rejects_unterminated_archive_symbol_index() {
    let mut body = Vec::new();
    body.extend_from_slice(&1u32.to_be_bytes());
    body.extend_from_slice(&8u32.to_be_bytes());
    body.extend_from_slice(b"symbol");
    let bytes = archive_member("/", &body, body.len());
    let error = bald_test_support_par::par(|par| Archive::parse(par, &bytes)).err().unwrap().to_string();
    assert!(error.contains("not NUL-terminated"), "{error}");
}

#[test]
fn derives_and_reads_short_import_export_names() {
    let undecorated = short_import(IMPORT_NAME_UNDECORATE, b"_decorated@16\0fixture.dll\0");
    assert_eq!(parse_short_import(&undecorated).unwrap().import_name, "decorated");

    let export_as = short_import(IMPORT_NAME_EXPORTAS, b"public_symbol\0fixture.dll\0actual_export\0");
    assert_eq!(parse_short_import(&export_as).unwrap().import_name, "actual_export");
}

#[test]
fn archived_gl_objects_are_members_not_bad_imports() {
    let mut anonymous = short_import(IMPORT_NAME_EXPORTAS, b"x\0y.dll\0");
    Le::put_at::<u16>(&mut anonymous, 4, 1);
    let archive = archive_member("gl.obj/", &anonymous, anonymous.len());
    let parsed = bald_test_support_par::par(|par| Archive::parse(par, &archive)).unwrap();
    assert!(matches!(parsed.members[0].1, bald_coff_archive::Member::Coff(_)));
}
