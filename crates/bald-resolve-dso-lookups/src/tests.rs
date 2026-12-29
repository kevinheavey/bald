use super::{VersionDefinitions, collect};
use bald_binary_read::endian::{ByteOrder, Le};
use bald_dynamic::{DsoRef, DsoRefKind, SharedObject, export_candidate_names};
use bald_input_storage::LinkStorage;
use bald_input_types::GlobalId;
use bald_par::Mutex;

fn image(strings: &[u8; 14]) -> Vec<u8> {
    let symbols = (256 + strings.len()).next_multiple_of(8);
    let mut data = vec![0; symbols + 72];
    data[..7].copy_from_slice(b"\x7fELF\x02\x01\x01");
    Le::put_at(&mut data, 16, 3u16);
    Le::put_at(&mut data, 18, 62u16);
    Le::put_at(&mut data, 20, 1u32);
    Le::put_at(&mut data, 40, 64u64);
    Le::put_at(&mut data, 52, 64u16);
    Le::put_at(&mut data, 58, 64u16);
    Le::put_at(&mut data, 60, 3u16);
    data[256..256 + strings.len()].copy_from_slice(strings);
    for (section, kind, offset, len, link, first, entry) in
        [(1, 3u32, 256, strings.len(), 0u32, 0u32, 0u64), (2, 11, symbols, 72, 1, 1, 24)]
    {
        let at = 64 + section * 64;
        Le::put_at::<u32>(&mut data, at + 4, kind);
        Le::put_at(&mut data, at + 24, offset as u64);
        Le::put_at(&mut data, at + 32, len as u64);
        Le::put_at::<u32>(&mut data, at + 40, link);
        Le::put_at::<u32>(&mut data, at + 44, first);
        Le::put_at(&mut data, at + 48, 8u64);
        Le::put_at::<u64>(&mut data, at + 56, entry);
    }
    for (index, name) in [(1, 1u32), (2, 7)] {
        let at = symbols + index * 24;
        Le::put_at::<u32>(&mut data, at, name);
        data[at + 4] = 0x11;
        Le::put_at::<u16>(&mut data, at + 6, 0xfff1u16);
    }
    data
}

fn reference(name: &'static [u8], kind: DsoRefKind) -> DsoRef<'static> {
    DsoRef { variant_cc: false, name, kind, sym_type: 0, versioned: name.contains(&b'@'), symbol_index: 0 }
}

#[test]
fn default_versions_match_exact_definitions_across_index_and_scan_paths() {
    let storage = LinkStorage::new();
    let bytes = image(b"\0foo@V\0foo@VX\0");
    let dsos: Vec<_> = bald_test_support_par::par(|par| {
        (0..300)
            .map(|_| {
                let mut dso = SharedObject::parse(par, &storage, "lib.so".into(), "lib.so", &bytes, false).unwrap();
                dso.refs.push(reference(b"bar@V", DsoRefKind::Strong));
                dso
            })
            .collect()
    });
    for workers in [1, 4] {
        let pool = rayon::ThreadPoolBuilder::new().num_threads(workers).build().unwrap();
        bald_test_support_par::install(&pool, |par| {
            // Direct probes, more library keys than requests, and more
            // requests than keys. Both lists can contain duplicates.
            let names: &[(&[u8], &[u8])] = &[(b"foo", b"V"), (b"bar", b"V"), (b"foo", b"X"), (b"foo", b"VX")];
            for (libraries, requests) in [(1, 4), (300, 4), (1, 600)] {
                let defaults = (0..requests).map(|i| names[i % names.len()]);
                let defs = VersionDefinitions::new(par, &dsos[..libraries], defaults);
                assert!(defs.contains(b"foo@V"));
                assert!(defs.contains(b"foo@VX"));
                assert!(!defs.contains(b"foo@X"));
                assert!(!defs.contains(b"bar@V"));
            }
        });
    }
}

#[test]
fn one_and_two_workers_keep_definition_reference_and_needed_slots() {
    let storage = LinkStorage::new();
    let bytes = image(b"\0first\0second\0");
    let mut dsos: Vec<_> = ["first.so", "second.so", "needed.so"]
        .into_iter()
        .map(|name| {
            bald_test_support_par::par(|par| SharedObject::parse(par, &storage, name.into(), name, &bytes, false))
                .unwrap()
        })
        .collect();
    assert!(dsos.iter().all(|dso| dso.defs.len() == 2));
    for dso in &mut dsos {
        dso.refs = vec![
            reference(b"strong", DsoRefKind::Strong),
            reference(b"libdependency.so", DsoRefKind::Needed),
            reference(b"first", DsoRefKind::Weak),
            reference(b"versioned@V1", DsoRefKind::Strong),
            reference(b"missing", DsoRefKind::Weak),
        ];
    }
    let context = bald_input_name::NameHashContext::default();
    let (direct, needed) = dsos.split_at(2);
    let lookup = |name: &[u8]| match name {
        b"first" => Some(GlobalId::from_usize_unchecked(0)),
        b"second" => Some(GlobalId::from_usize_unchecked(1)),
        b"strong" => Some(GlobalId::from_usize_unchecked(2)),
        b"versioned@V1" => Some(GlobalId::from_usize_unchecked(3)),
        _ => None,
    };
    for workers in [1, 2] {
        let pool = rayon::ThreadPoolBuilder::new().num_threads(workers).build().unwrap();
        bald_test_support_par::install(&pool, |par| {
            for (direct, needed) in [(direct, needed), (&[][..], &[][..])] {
                let expected_names = export_candidate_names(direct, needed);
                let expected: Vec<_> = expected_names.iter().map(|name| lookup(name)).collect();
                for mode in 0..3 {
                    let calls = Mutex::new(Vec::new());
                    let native = |id: GlobalId| mode == 2 || mode == 1 && id.index() == 3;
                    let (found, regular) = collect(
                        par,
                        direct,
                        needed,
                        (context.keys(), |name: &[u8], confirm: Option<u64>| {
                            assert!(confirm.is_none_or(|c| c == bald_input_name::name_confirm(context.keys(), name)));
                            calls.with(|calls| calls.push(name.to_vec()));
                            lookup(name)
                        }),
                        native,
                        None,
                    );
                    assert_eq!(found, expected);
                    assert_eq!(regular, expected.iter().copied().flatten().any(native));
                    let mut seen = calls.into_inner();
                    let mut names: Vec<_> = expected_names.iter().map(|name| name.to_vec()).collect();
                    if workers != 1 {
                        seen.sort();
                        names.sort();
                    }
                    assert_eq!(seen, names, "each name looked up once, including misses and duplicates");
                }
            }
        });
    }
}

#[test]
fn versioned_lookup_prefers_exact_names_and_leaves_confirmations_unused() {
    let storage = LinkStorage::new();
    let bytes = image(b"\0foo@V\0foo@VX\0");
    let exact = GlobalId::from_usize_unchecked(1);
    let fallback = GlobalId::from_usize_unchecked(2);
    let defaults = [(b"foo@V".to_vec(), fallback), (b"foo@VX".to_vec(), fallback)].into_iter().collect();
    for workers in [1, 2] {
        let pool = rayon::ThreadPoolBuilder::new().num_threads(workers).build().unwrap();
        bald_test_support_par::install(&pool, |par| {
            let dso = SharedObject::parse(par, &storage, "lib.so".into(), "lib.so", &bytes, false).unwrap();
            let libraries = [dso];
            let names = export_candidate_names(&libraries, &[]);
            assert_eq!(names.len(), 2);
            let context = bald_input_name::NameHashContext::default();
            let lookup = |name: &[u8], confirm: Option<u64>| {
                assert!(confirm.is_none());
                (name == b"foo@V").then_some(exact)
            };
            for use_defaults in [false, true] {
                let empty = rustc_hash::FxHashMap::default();
                let (found, regular) = collect(
                    par,
                    &libraries,
                    &[],
                    (context.keys(), lookup),
                    |id| id == fallback,
                    Some(if use_defaults { &defaults } else { &empty }),
                );
                for (id, name) in found.iter().zip(&names) {
                    let expected = if *name == b"foo@V" { Some(exact) } else { use_defaults.then_some(fallback) };
                    assert_eq!(*id, expected);
                }
                assert_eq!(found.len(), names.len());
                assert_eq!(regular, use_defaults);
            }
            // Only the first link that asks for confirmations can cache them.
            let other = bald_input_name::NameHashContext::default();
            assert!(libraries[0].defs.confirms(par, other.keys()).is_some());
        });
    }
}
