use bald_dso_definitions::Map;
use bald_dso_first_definition::{FirstDefinitions, mention::FirstMentions, request::Requests};
use bald_dynamic::{DsoRef, DsoRefKind, SharedObject, first_definition};
use bald_input_storage::LinkStorage;

const NAMES: [&[u8]; 9] = [b"a", b"b", b"c", b"a@V1", b"b@V2", b"a@@V1", b"a@@V2", b"b@@V2", b"missing"];

#[test]
fn an_index_answers_as_the_walk_does() {
    let storage = LinkStorage::new();
    let image = bald_test_support_elf_images::shared_image(0x12);
    bald_test_support_par::par(|par| {
        let one = SharedObject::parse(par, &storage, "l.so".into(), "l.so", &image, false).unwrap();
        let symbol = **one.defs.get(b"f1").unwrap();
        // Library `i` defines the keys in the bits of a scrambled `i`, so names
        // repeat, and each definition's value says whose it is.
        let dsos: Vec<_> = (0..200usize)
            .map(|i| {
                let bits = (i * 37 % 64) & !(i % 7);
                let mut defs = Map::default();
                for (bit, &name) in NAMES[..5].iter().enumerate().filter(|(bit, _)| bits & (1 << bit) != 0) {
                    let version = [Some(&b"V1"[..]), Some(b"V2"), None][(i + bit) % 3];
                    let mut symbol = symbol;
                    (symbol.value, symbol.version) = (i as u64, version);
                    defs.insert(name, &*Box::leak(Box::new(symbol)));
                }
                let mut dso = one.with_defs(defs);
                for (_, name) in NAMES.into_iter().enumerate().skip(5).filter(|(at, _)| (at + i) % 31 == 0) {
                    let kind = [DsoRefKind::Strong, DsoRefKind::Weak, DsoRefKind::Needed][i % 3];
                    dso.refs.push(DsoRef {
                        variant_cc: false,
                        symbol_index: 0,
                        versioned: false,
                        name,
                        kind,
                        sym_type: (i / 3 % 2) as u8,
                    });
                }
                dso
            })
            .collect();
        for from in 0..dsos.len() {
            let dsos: Vec<_> = dsos[from..].iter().collect();
            let walk = FirstDefinitions::new(par, dsos.clone(), 1);
            let index = FirstDefinitions::new(par, dsos.clone(), usize::MAX);
            assert!(!walk.is_indexed() && index.is_indexed());
            let mentions = FirstMentions::new(par, dsos.clone(), usize::MAX, true);
            for name in NAMES {
                let typed = |dso: &&SharedObject<'_>| {
                    (dso.refs.iter()).any(|r| r.name == name && r.kind != DsoRefKind::Needed && r.sym_type != 0)
                };
                let first = first_definition(dsos.iter().copied().enumerate(), name).map(|(at, _)| at);
                let first = first.or_else(|| dsos.iter().position(typed)).unwrap_or(dsos.len());
                let indexed = dsos.iter().any(|dso| !dso.refs.is_empty());
                assert_eq!(
                    mentions.skip(name),
                    if indexed || first < dsos.len() { first } else { mentions.skip(name) }
                );
                let place =
                    |found: Option<(usize, &bald_dso_definitions::DsoSym<'_>)>| found.map(|(at, s)| (at, s.value));
                let expected = place(first_definition(dsos.iter().copied().enumerate(), name));
                assert_eq!(place(walk.get(name)), expected);
                assert_eq!(place(index.get(name)), expected);
                let has = dsos.iter().any(|dso| dso.defs.contains_key(name));
                assert_eq!((walk.has_key(name), index.has_key(name)), (has, has));
                // A reference can bind to a default version in any provider
                // or to an explicit key, even when a different version comes first.
                for version in [b"V1".as_slice(), b"V2", b"missing", b"", b"\x80"] {
                    let key = [name, b"@", version].concat();
                    let found = dsos.iter().any(|dso| {
                        dso.defs.contains_key(&key) || dso.definition(name).is_some_and(|s| s.version == Some(version))
                    });
                    let missing = (!found).then_some(key);
                    assert_eq!(walk.missing_version(name, version), missing);
                    assert_eq!(index.missing_version(name, version), missing);
                }
            }
        }
    });
}

#[test]
fn the_first_provider_survives_underestimated_and_overestimated_runs() {
    let storage = LinkStorage::new();
    let image = bald_test_support_elf_images::shared_image(0x12);
    let names: Vec<_> = (0..40_000).map(|i| format!("name{i}")).collect();
    for workers in [1, 2, 6] {
        let pool = rayon::ThreadPoolBuilder::new().num_threads(workers).build().unwrap();
        bald_test_support_par::install(&pool, |par| {
            let one = SharedObject::parse(par, &storage, "l.so".into(), "l.so", &image, false).unwrap();
            let symbol = *one.defs.get(b"f1").unwrap();
            let library = |from, to| {
                let mut definitions = Map::default();
                for name in &names[from..to] {
                    definitions.insert(name.as_bytes(), symbol);
                }
                one.with_defs(definitions)
            };
            let shared = library(0, 512);
            let wide = library(0, names.len());
            // Repeated exports before a much larger set of distinct names.
            let mut repeated = vec![&shared; 32];
            repeated.extend([&wide, &one]);
            let index = FirstDefinitions::new(par, repeated, usize::MAX);
            assert!(index.is_indexed());
            for (i, name) in names.iter().enumerate() {
                let expected = if i < 512 { 0 } else { 32 };
                assert_eq!(index.get(name.as_bytes()).unwrap().0, expected);
            }
            assert_eq!(index.get(b"f1").unwrap().0, 33);
            // Small libraries contribute to the estimate too. Their keys may
            // also appear in a later library that crosses several sample points.
            let small = library(0, 192);
            let mut many = vec![&small; 120];
            many.extend([&wide, &one]);
            let index = FirstDefinitions::new(par, many, usize::MAX);
            assert!(index.is_indexed());
            assert_eq!(index.get(names[191].as_bytes()).unwrap().0, 0);
            assert_eq!(index.get(names[192].as_bytes()).unwrap().0, 120);
            assert_eq!(index.get(b"f1").unwrap().0, 121);

            // The same names in two libraries can also cost less than the estimate.
            let index = FirstDefinitions::new(par, vec![&one, &wide, &wide, &shared], usize::MAX);
            assert!(index.is_indexed());
            assert_eq!(index.get(b"f1").unwrap().0, 0);
            for name in &names {
                assert_eq!(index.get(name.as_bytes()).unwrap().0, 1);
            }
            assert!(!index.has_key(b"missing"));
        });
    }
}

#[test]
fn gathered_requests_answer_as_the_walk_does() {
    let storage = LinkStorage::new();
    let image = bald_test_support_elf_images::shared_image(0x12);
    bald_test_support_par::par(|par| {
        let one = SharedObject::parse(par, &storage, "l.so".into(), "l.so", &image, false).unwrap();
        let mut dsos = [one.with_defs(Map::default()), one.with_defs(Map::default())];
        let kinds = [DsoRefKind::Strong, DsoRefKind::Weak, DsoRefKind::Needed];
        for (at, name) in NAMES.into_iter().enumerate().skip(1).cycle().take(1 << 17) {
            let (kind, versioned) = (kinds[at % 3], at % 4 == 0);
            let symbol = DsoRef { variant_cc: false, symbol_index: 0, versioned, name, kind, sym_type: 0 };
            dsos[at / 5].refs.push(symbol);
        }
        // The number of questions is an estimate: it chooses only the method.
        let (walk, index) = (Requests::new(dsos.iter(), 1), Requests::new(dsos.iter(), 1 << 20));
        for name in NAMES {
            let expected = (dsos.iter().flat_map(|dso| &dso.refs))
                .any(|r| r.kind != DsoRefKind::Needed && !r.versioned && r.name == name);
            assert_eq!((walk.contains(name), index.contains(name)), (expected, expected), "{name:?}");
        }
        let many: Vec<_> = (0..1 << 17).map(|at| format!("p{at}").into_bytes()).collect();
        assert!(!many.iter().any(|name| index.contains(name)));
    });
}
