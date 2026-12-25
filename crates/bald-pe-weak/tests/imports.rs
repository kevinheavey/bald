use bald_binary_read::endian::{ByteOrder, Le};
use bald_coff::CoffObject;
use bald_coff_archive::{IMPORT_TYPE_CODE, IMPORT_TYPE_DATA, ShortImport};
use bald_pe_weak::Selection;

fn weak() -> Vec<u8> {
    let mut bytes = vec![0; 20 + 3 * 18 + 4];
    Le::put_at::<u16>(&mut bytes, 0, 0x8664u16);
    Le::put_at(&mut bytes, 8, 20u32);
    Le::put_at(&mut bytes, 12, 3u32);
    bytes[20..24].copy_from_slice(b"hook");
    bytes[36..38].copy_from_slice(&[105, 1]);
    Le::put_at(&mut bytes, 38, 2u32);
    Le::put_at(&mut bytes, 42, 3u32);
    bytes[56..60].copy_from_slice(b"zero");
    Le::put_at(&mut bytes, 68, -1i16);
    bytes[72] = 3;
    Le::put_at(&mut bytes, 74, 4u32);
    bytes
}

#[test]
fn selected_import_thunk_overrides_weak_alias_in_either_input_order() {
    let bytes = weak();
    for (object_rank, import_rank) in [(1, 5), (5, 1)] {
        let mut object = CoffObject::parse("weak.obj", &bytes).unwrap();
        object.origin = object.origin.with_rank(object_rank);
        let objects = [object];
        let mut import = ShortImport {
            machine: 0x8664,
            dll: "hook.dll".into(),
            name: "hook".into(),
            import_name: "hook".into(),
            import_type: IMPORT_TYPE_CODE,
            name_type: 1,
            direct_dll: false,
            ordinal_or_hint: 0,
            library: "hook.lib".into(),
            member: (import_rank, 100),
        };
        let mut selection = Selection::default();
        selection.add_object::<true>(&objects, 0, false, Some(std::slice::from_ref(&import))).unwrap();
        assert!(selection.names.is_empty());
        assert!(selection.local.is_empty(), "the zero fallback cannot define the imported name");
        import.import_type = IMPORT_TYPE_DATA;
        let mut selection = Selection::default();
        selection.add_object::<true>(&objects, 0, false, Some(&[import])).unwrap();
        assert_eq!(selection.names.get(b"hook".as_slice()), Some(&b"zero".as_slice()));
    }
}

#[test]
fn gnu_auto_import_alias_supplants_an_existing_optional_default() {
    let old_bytes = weak();
    let mut imported_bytes = weak();
    imported_bytes[56..64].fill(0);
    Le::put_at(&mut imported_bytes, 60, 4u32);
    imported_bytes[68..70].fill(0);
    imported_bytes[72] = 2;
    Le::put_at(&mut imported_bytes, 74, 15u32);
    imported_bytes.extend_from_slice(b"__imp_hook\0");
    let objects = [
        CoffObject::parse("optional.obj", &old_bytes).unwrap(),
        CoffObject::parse("<auto-import>", &imported_bytes).unwrap(),
    ];
    for gnu in [false, true] {
        let mut selection = Selection::default().gnu_ld(gnu);
        selection.add_object::<true>(&objects, 0, false, None).unwrap();
        selection.add_object::<true>(&objects, 1, false, None).unwrap();
        let expected: &[u8] = if gnu { b"__imp_hook" } else { b"zero" };
        assert_eq!(selection.names.get(b"hook".as_slice()), Some(&expected));
        assert_eq!(selection.ordered, [(b"hook".as_slice(), expected)]);
        assert_eq!(selection.local.is_empty(), gnu);
    }
}

#[test]
fn many_auto_import_aliases_load_before_and_with_their_object() {
    let count = 100_000;
    let mut bytes = vec![0; 20];
    Le::put_at::<u16>(&mut bytes, 0, 0x8664u16);
    Le::put_at(&mut bytes, 8, 20u32);
    Le::put_at(&mut bytes, 12, 3 * count);
    let mut strings = vec![0; 4];
    for i in 0..count {
        let mut symbols = [0; 3 * 18];
        // The name and, before it in the string table, its import slot's.
        Le::put_at(&mut symbols, 4, strings.len() as u32 + 6);
        symbols[16..18].copy_from_slice(&[105, 1]);
        Le::put_at(&mut symbols, 18, 3 * i + 2);
        Le::put_at(&mut symbols, 22, 3u32);
        Le::put_at(&mut symbols, 40, strings.len() as u32);
        symbols[52] = 2;
        bytes.extend_from_slice(&symbols);
        strings.extend_from_slice(format!("__imp_data{i}\0").as_bytes());
    }
    let size = strings.len() as u32;
    Le::put_at(&mut strings, 0, size);
    bytes.extend_from_slice(&strings);
    let objects = [CoffObject::parse("<auto-import>", &bytes).unwrap()];
    let mut selection = Selection::default().gnu_ld(true);
    selection.add_object::<true>(&objects, 0, false, None).unwrap();
    assert_eq!(selection.ordered.len(), count as usize);
    assert!(selection.ordered.iter().all(|&(name, slot)| slot.strip_prefix(b"__imp_") == Some(name)));
}

#[test]
fn absent_object_is_an_error() {
    assert!(Selection::default().add_object::<true>(&[], 0, false, None).is_err());
}

#[test]
fn a_direct_dll_function_is_kept_from_weak_defaults_by_any_strong_reference() {
    const NAMES: usize = 60_000;
    // The first object has a weak external for each name, whose default is its
    // first symbol; the second refers to every other name.
    let object = |weak: bool| {
        let symbols = 1 + NAMES * (1 + usize::from(weak));
        let mut bytes = vec![0; 20 + symbols * 18 + 4];
        Le::put_at::<u16>(&mut bytes, 0, 0x8664u16);
        Le::put_at(&mut bytes, 8, 20u32);
        Le::put_at(&mut bytes, 12, symbols as u32);
        bytes[20..24].copy_from_slice(b"zero");
        Le::put_at(&mut bytes, 32, -1i16);
        bytes[36] = 3;
        for name in 0..NAMES {
            let at = 20 + 18 * (1 + name * (1 + usize::from(weak)));
            if weak || name % 2 == 0 {
                bytes[at..at + 6].copy_from_slice(format!("f{name:05}").as_bytes());
            } else {
                bytes[at] = b'x';
            }
            bytes[at + 16] = if weak { 105 } else { 2 };
            bytes[at + 17] = weak.into();
            if weak {
                Le::put_at(&mut bytes, at + 22, 3u32);
            }
        }
        Le::put_at(&mut bytes, 20 + symbols * 18, 4u32);
        bytes
    };
    let bytes = [object(true), object(false)];
    let objects = bytes.each_ref().map(|bytes| CoffObject::parse("o.obj", bytes).unwrap());
    for direct_dll in [false, true] {
        let imports: Vec<_> = (0..NAMES)
            .map(|name| ShortImport {
                machine: 0x8664,
                dll: "f.dll".into(),
                name: format!("f{name:05}").into(),
                import_name: format!("f{name:05}").into(),
                import_type: IMPORT_TYPE_CODE,
                name_type: 1,
                direct_dll,
                ordinal_or_hint: 0,
                library: "f.dll".into(),
                member: (0, 0),
            })
            .collect();
        let mut selection = Selection::default().gnu_ld(true);
        selection.add_object::<true>(&objects, 0, false, Some(&imports)).unwrap();
        assert_eq!(selection.names.len(), if direct_dll { NAMES / 2 } else { 0 });
        assert!(!selection.names.contains_key(b"f00002".as_slice()));
        assert_eq!(selection.names.contains_key(b"f00003".as_slice()), direct_dll);
    }
}
