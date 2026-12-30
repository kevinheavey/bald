use bald_coff::CoffObject;
use bald_pe_msvc_ltcg::{Sources, split};

fn put(bytes: &mut [u8], at: usize, value: u32) {
    bytes[at..at + 4].copy_from_slice(&value.to_le_bytes());
}

// Two compilands, one untyped and one PCH provider. A separate symbol
// stream is relocated against the function in section four.
fn object() -> Vec<u8> {
    let mut obj = vec![0; 20 + 5 * 40];
    obj[..4].copy_from_slice(&[0x64, 0x86, 5, 0]);
    let mut append = |i: usize, name: &[u8], data: &[u8]| {
        let at = 20 + i * 40;
        obj[at..at + name.len()].copy_from_slice(name);
        let offset = obj.len() as u32;
        put(&mut obj, at + 16, data.len() as u32);
        put(&mut obj, at + 20, offset);
        put(&mut obj, at + 36, if name == b".text" { 0x6010_0020 } else { 0x4210_0040 });
        obj.extend_from_slice(data);
    };
    let mut name = [4u32, 0xf1, 10, 0x11010008, 0, 97].map(u32::to_le_bytes).concat();
    append(0, b".debug$S", &name);
    name[20] = b'b';
    append(1, b".debug$S", &name);
    append(2, b".debug$P", &4u32.to_le_bytes());
    append(3, b".text", &[0xc3]);
    append(4, b".debug$S", &4u32.to_le_bytes());
    let reloc = obj.len() as u32;
    put(&mut obj, 20 + 4 * 40 + 24, reloc);
    obj[20 + 4 * 40 + 32] = 1;
    obj.extend_from_slice(&[0, 0, 0, 0, 0, 0, 0, 0, 0xb, 0]);
    put(&mut obj, 8, reloc + 10);
    put(&mut obj, 12, 1);
    let mut symbol = [0; 18];
    symbol[0] = b'f';
    symbol[12] = 4;
    symbol[16] = 2;
    obj.extend_from_slice(&symbol);
    obj.extend_from_slice(&4u32.to_le_bytes());
    obj
}

fn owners(count: u32, target: u32) -> Vec<u8> {
    [count, 0, 0, 0, target, 0].map(u32::to_le_bytes).concat()
}

#[test]
fn untyped_module_and_pch_provider_preserve_relocation_owners() {
    for target in [1, 2] {
        let mut bytes = object();
        let split = split(&mut bytes, None, None, &owners(2, target)).unwrap();
        assert_eq!(split.len(), 2);
        let objects = [CoffObject::parse("generated", &bytes).unwrap()];
        let sources = Sources::new(&objects);
        for (i, data) in split.iter().enumerate() {
            let part = CoffObject::parse("module", data).unwrap();
            let mut expected = if i == 0 { vec![0] } else { vec![1, 2] };
            if i == 1 {
                assert_eq!(part.section_name_at(1), b".debug$P");
            }
            if i + 1 == target as usize {
                expected.push(4);
            }
            assert_eq!(sources.source(&part).unwrap(), Some((0, expected)));
        }
    }
}

/// C2 names no owner for its copies of functions. Two files have a static `f`:
/// a copy belongs to the one before it.
#[test]
fn copies_of_functions_belong_to_the_file_of_the_nearest_original() {
    // The sections of the originals, and the first file's code.
    for (first, second, copy, expected) in [(1, 2, 4, Some(1)), (1, 5, 4, Some(0)), (5, 5, 4, None)] {
        let mut bytes = object();
        let table = bytes.len() - 22;
        let symbol = |name: &[u8], section: u8| {
            let mut symbol = [0; 18];
            symbol[..name.len()].copy_from_slice(name);
            symbol[12] = section;
            symbol[16] = 3;
            symbol
        };
        bytes.truncate(table);
        bytes.extend([symbol(b"f$s$12", copy), symbol(b"f", second), symbol(b"f", first)].concat());
        bytes.extend_from_slice(&4u32.to_le_bytes());
        put(&mut bytes, 12, 3);
        let split = split(&mut bytes, None, None, &[2u32, 1, 2, 0, 0, 0].map(u32::to_le_bytes).concat());
        let Some(expected) = expected else {
            assert!(split.is_err());
            continue;
        };
        let split = split.unwrap();
        // Each part has a section more, which says where it is from.
        let sections = |i: usize| CoffObject::parse("module", &split[i]).unwrap().sections.len();
        assert_eq!([sections(0), sections(1)], if expected == 0 { [3, 3] } else { [2, 4] });
    }
}

/// harfbuzz has a table in an inline function that no code uses in the end. Each
/// file keeps a copy, and C2 does not say which is whose.
#[test]
fn static_data_without_a_known_file_has_no_debug_record() {
    // Static data, external data, and static code.
    for (storage, flags, accepted) in [(3, 0x4010_0040, true), (2, 0x4010_0040, false), (3, 0x6010_0020, false)] {
        let mut bytes = object();
        let symbol = bytes.len() - 22;
        bytes[symbol + 16] = storage;
        put(&mut bytes, 20 + 3 * 40 + 36, flags);
        let split = split(&mut bytes, None, None, &owners(2, 0));
        assert_eq!(split.is_ok(), accepted);
        let Ok(split) = split else { continue };
        // Each part has a section more, which says where it is from.
        let sections = |i: usize| CoffObject::parse("module", &split[i]).unwrap().sections.len();
        assert_eq!([sections(0), sections(1)], [2, 3]);
        // Nothing else may take the record for one of the whole object.
        assert_ne!(&bytes[20 + 4 * 40..][..8], b".debug$S");
    }
}

#[test]
fn malformed_fallback_map_cannot_redirect_or_consume_debug_streams() {
    for data in [owners(2, 0), owners(2, 3), owners(3, 1), vec![0; 5]] {
        let mut bytes = object();
        assert!(split(&mut bytes, None, None, &data).is_err());
        assert_eq!(bytes, object());
    }
}

#[test]
fn invalid_ipdb_ranges_and_layouts_fail_closed() {
    assert!(split(&mut object(), Some(&[0; 64]), None, &[]).is_err());
}

#[test]
fn static_procedures_require_unique_embedded_ids_and_names() {
    // Two .debug$T streams both define f. Optionally put the second
    // definition after another type, changing its module-local ID.
    for (shift, id, external, mapped, want) in [
        (true, 0x1000, false, 0, Some(0)),
        (true, 0x1001, false, 0, Some(1)),
        (false, 0x1000, false, 0, None),
        (true, 0x1002, false, 0, None),
        (true, 0x1000, true, 0, None),
        (false, 0x1000, false, 2, Some(1)),
    ] {
        let mut data = object();
        // Insert a type section after the first header, moving the
        // second header and updating raw data and relocation offsets.
        data.splice(60..60, [0; 40]);
        data[2] = 6;
        for at in [8, 40, 120, 160, 200, 240, 244] {
            let old = u32::from_le_bytes(data[at..at + 4].try_into().unwrap());
            put(&mut data, at, old + 40);
        }
        let table = data.len() - 22;
        data[table + 12] = 5;
        data[table + 16] = 3;
        for section in [1, 3] {
            let mut types = 4u32.to_le_bytes().to_vec();
            if section == 3 && shift {
                let leaf = if external { 0x1515u16 } else { 0x1001 };
                types.extend([6, 0]);
                types.extend(leaf.to_le_bytes());
                types.extend([0; 4]);
            }
            types.extend([0x1601000eu32, 0, 0x74, 102].map(u32::to_le_bytes).concat());
            let at = 20 + section * 40;
            data[at..at + 8].copy_from_slice(b".debug$T");
            let offset = data.len() as u32;
            put(&mut data, at + 16, types.len() as u32);
            put(&mut data, at + 20, offset);
            data.extend(types);
        }
        let mut symbols = [4u32, 0xf1, 44, 0x1146002a].map(u32::to_le_bytes).concat();
        symbols.resize(56, 0);
        put(&mut symbols, 12 + 28, id);
        symbols[12 + 39] = b'f';
        let offset = data.len() as u32;
        put(&mut data, 236, symbols.len() as u32);
        put(&mut data, 240, offset);
        data.extend(symbols);
        let map = [2u32, 0, 0, 0, 0, mapped, 0].map(u32::to_le_bytes).concat();
        let result = split(&mut data, None, None, &map);
        if let Some(owner) = want {
            let parts = result.unwrap();
            assert_eq!(CoffObject::parse("owner", &parts[owner]).unwrap().sections.len(), 4);
        } else {
            assert!(result.unwrap_err().to_string().contains("C2 does not say"));
        }
    }
}

#[test]
fn unknown_layout_requires_a_separate_map_and_never_caches_it() {
    let mut db = [0; 80];
    put(&mut db, 0, 0x7f512e48);
    put(&mut db, 4, 0x421);
    put(&mut db, 12, 19);
    put(&mut db, 16, 54);
    let check = |db: &[u8], map: &[u8]| {
        bald_pe_msvc_ltcg::split_with(&mut object(), Some(db), None, map, None, |_| panic!("cached fallback"))
    };
    assert!(check(&db, &[]).is_err());
    assert!(check(&db, &owners(2, 3)).is_err());
    let map = owners(2, 1);
    assert_eq!(check(&db, &map).unwrap(), split(&mut object(), None, None, &map).unwrap());
    put(&mut db, 4, 0x420);
    put(&mut db, 16, 52);
    assert!(check(&db, &map).is_err());
    put(&mut db, 0, 0);
    assert!(check(&db, &map).is_err());
}
