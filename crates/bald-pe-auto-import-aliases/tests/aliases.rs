use bald_coff::CoffObject;
use bald_coff_types::{IMAGE_FILE_MACHINE_AMD64, IMAGE_FILE_MACHINE_ARM64, SymbolId};
use bald_pe_auto_import_aliases::Aliases;
use bald_pe_auto_import_aliases::object;
use bald_pe_extract_types::ExtractionCache;
use std::sync::Arc;

#[test]
fn generated_aliases_preserve_exact_names_and_weak_fallback_records() {
    let names: &[&[u8]] = &[
        b"ordinary",
        b"d\xffabcdef",
        b"d\xc3abcdef",
        b"d\xc3\xa9abcde",
        b"d=abcdxx",
        b"=dabcdef",
        b"d==abcxx",
        b"d abcdxx",
        b"d\tabcdxx",
        b"a-long-name\xff=\"\\",
    ];
    let aliases: Vec<_> = names.iter().map(|name| (name.to_vec(), [b"__imp_".as_slice(), name].concat())).collect();
    for machine in [IMAGE_FILE_MACHINE_AMD64, IMAGE_FILE_MACHINE_ARM64] {
        let bytes = object(machine, &aliases).unwrap();
        let parsed = CoffObject::parse("<auto-import>", &bytes).unwrap();
        assert_eq!(parsed.header.machine, machine);
        assert!(parsed.directives().next().is_none());
        for (index, (source, target)) in aliases.iter().enumerate() {
            let weak = SymbolId::from_u32((3 * index + 1) as u32);
            let (fallback, search) = parsed.weak_external(weak).unwrap();
            assert_eq!(search, 3);
            assert_eq!(parsed.symbol_name(&parsed.symbols.at(weak.index())), source);
            assert_eq!(parsed.symbol_name(&parsed.symbols.at(fallback.index())), target);
        }
    }
}

#[test]
fn generated_aliases_reject_empty_and_nul_names() {
    for name in [b"".as_slice(), b"embedded\0nul"] {
        assert!(object(IMAGE_FILE_MACHINE_AMD64, &[(name.to_vec(), b"target".to_vec())]).is_err());
        assert!(object(IMAGE_FILE_MACHINE_AMD64, &[(b"source".to_vec(), name.to_vec())]).is_err());
    }
}

#[test]
fn optional_alias_targets_require_actual_frontier_demand() {
    let bytes =
        bald_pe_command_symbols::summary::object(IMAGE_FILE_MACHINE_AMD64, b" /alternatename:alias=values", &[])
            .unwrap();
    let objects = [Arc::new(CoffObject::parse("directive.obj", &bytes).unwrap())];
    let mut cache = ExtractionCache::default();
    let value = cache.names.intern(b"values");
    let indirect = cache.names.intern(b"__imp_values");
    cache.definers.resize(indirect + 1, None);
    cache.definers[indirect] = Some((0, 0));
    let mut discovery = Aliases::default();
    assert!(bald_test_support_par::par(|par| discovery.discover(par, &objects, &[], &cache, true)).unwrap().is_none());
    cache.active_alias_targets.insert(value);
    assert_eq!(
        bald_test_support_par::par(|par| discovery.discover(par, &objects, &[], &cache, true)).unwrap(),
        Some(vec![(b"values".to_vec(), b"__imp_values".to_vec())])
    );
}

/// Each `.refptr.X` stub becomes an alias of `__imp_X`, in section order, and
/// every symbol that names it is undefined. Minutes if each stub searched the
/// symbol table for its own.
#[test]
fn reference_pointers_become_aliases_of_their_slots() {
    const N: usize = 60_000;
    let (sections, relocs, symbols) = (56, 56 + N * 40, 56 + N * 50);
    let mut bytes = vec![0; symbols];
    let put = |bytes: &mut Vec<u8>, at: usize, value: u32| bytes[at..at + 4].copy_from_slice(&value.to_le_bytes());
    let names: Vec<Vec<u8>> = (0..N).map(|i| format!("v{i}").into_bytes()).collect();
    let mut strings = Vec::new();
    // Symbols in descending order: stub i's is 2 * (N - 1 - i), then its target's.
    for i in (0..N).rev() {
        for (name, section) in [([b".refptr.", &names[i][..]].concat(), i as u32 + 1), (names[i].clone(), 0)] {
            bytes.extend_from_slice(&[0; 4]);
            bytes.extend_from_slice(&(4 + strings.len() as u32).to_le_bytes());
            bytes.extend_from_slice(&0u32.to_le_bytes());
            bytes.extend_from_slice(&section.to_le_bytes());
            bytes.extend_from_slice(&[0, 0, 2, 0]);
            strings.extend_from_slice(&name);
            strings.push(0);
        }
    }
    bytes.extend_from_slice(&(4 + strings.len() as u32).to_le_bytes());
    bytes.extend_from_slice(&strings);
    for i in 0..N {
        let header = sections + i * 40;
        bytes[header..header + 6].copy_from_slice(b".rdata");
        put(&mut bytes, header + 16, 8);
        put(&mut bytes, header + 24, (relocs + i * 10) as u32);
        bytes[header + 32] = 1;
        put(&mut bytes, relocs + i * 10 + 4, 2 * (N - 1 - i) as u32 + 1);
        bytes[relocs + i * 10 + 8] = 1;
    }
    bytes[2..6].copy_from_slice(&[0xff, 0xff, 2, 0]);
    bytes[6..8].copy_from_slice(&IMAGE_FILE_MACHINE_AMD64.to_le_bytes());
    bytes[12..28].copy_from_slice(b"\xc7\xa1\xba\xd1\xee\xba\xa9\x4b\xaf\x20\xfa\xf6\x6a\xa4\xdc\xb8");
    put(&mut bytes, 44, N as u32);
    put(&mut bytes, 48, symbols as u32);
    put(&mut bytes, 52, 2 * N as u32);
    let mut objects = [CoffObject::parse("stubs.obj", &bytes).unwrap()];
    // Every third variable is not imported: its stub stays.
    let imported: Vec<_> = names.iter().enumerate().filter(|(i, _)| i % 3 != 0).map(|(_, name)| name.clone()).collect();
    let aliases =
        bald_test_support_par::par(|par| bald_pe_auto_import_aliases::refptr_aliases(par, &mut objects, &imported));
    let expected: Vec<_> =
        imported.iter().map(|name| ([b".refptr.", &name[..]].concat(), [b"__imp_", &name[..]].concat())).collect();
    assert!(aliases == expected);
    for i in 0..N {
        let stub = &objects[0].symbols.at(2 * (N - 1 - i));
        assert_eq!(stub.section_number, if i % 3 == 0 { i as i32 + 1 } else { 0 });
        assert_eq!(objects[0].is_droppable_section(i), i % 3 != 0);
    }
}
