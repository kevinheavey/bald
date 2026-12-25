use super::{Member, SYMBOL_SIZE, Table, Tables, name_hash};
use bald_elf_types::{SHN_ABS, STB_GLOBAL, STB_LOCAL, STB_WEAK};
use rustc_hash::FxHashSet;
fn symbols() -> (Vec<u8>, Vec<u8>) {
    let mut symbols = vec![0; SYMBOL_SIZE];
    let mut strings = vec![0];
    for (name, binding, section) in [
        ("wanted", STB_GLOBAL, 0),
        ("weak", STB_WEAK, 0),
        ("local", STB_LOCAL, 0),
        ("defined", STB_GLOBAL, 1),
        ("absolute", STB_GLOBAL, SHN_ABS),
    ] {
        let at = symbols.len();
        symbols.resize(at + SYMBOL_SIZE, 0);
        symbols[at..at + 4].copy_from_slice(&(strings.len() as u32).to_le_bytes());
        symbols[at + 4] = binding << 4;
        symbols[at + 6..at + 8].copy_from_slice(&section.to_le_bytes());
        strings.extend_from_slice(name.as_bytes());
        strings.push(0);
    }
    (symbols, strings)
}
fn fixture<'a>(symbols: &'a [u8], strings: &'a [u8]) -> Tables<'a> {
    let tables = [(b"selected".as_slice(), true), (b"unselected".as_slice(), false)]
        .into_iter()
        .enumerate()
        .map(|(input, (data, selected))| Table {
            member: Member {
                path: input.to_string(),
                name: Some("member.o"),
                data,
                archive: None,
                recorded: selected.then(|| "archive(member.o)".into()),
            },
            symtab: symbols,
            strtab: strings,
            first_global: 1,
        })
        .collect();
    Tables::new(tables, None)
}
#[test]
fn reference_queries_keep_weak_uses_and_ignore_definitions_without_building_the_index() {
    bald_test_support_par::par(|par| {
        let (symbols, strings) = symbols();
        let tables = fixture(&symbols, &strings);
        let names: FxHashSet<Vec<u8>> = ["wanted", "weak", "local", "defined", "absolute", "want"]
            .into_iter()
            .map(|name| name.as_bytes().to_vec())
            .collect();
        let expected: FxHashSet<Vec<u8>> = [b"wanted".to_vec(), b"weak".to_vec()].into_iter().collect();
        let used = tables.references(par, &names, &FxHashSet::default()).unwrap();
        assert_eq!(used, expected);
        assert!(tables.lookup.get().is_none());
        let strong = [b"wanted".to_vec()].into_iter().collect();
        assert_eq!(tables.reference_strength::<true>(par, &names, &FxHashSet::default()).unwrap(), strong);
        // Definition/selection consumers can still request every global later.
        assert_eq!(tables.named(par, name_hash(b"defined")).count(), 2);
        assert!(tables.lookup.get().is_some());
        assert_eq!(tables.reference_strength::<true>(par, &names, &FxHashSet::default()).unwrap(), strong);
        assert_eq!(tables.references(par, &names, &FxHashSet::default()).unwrap(), expected);
    });
}
#[test]
fn unselected_members_cannot_supply_uses_when_the_changed_object_is_skipped() {
    bald_test_support_par::par(|par| {
        let (symbols, strings) = symbols();
        let tables = fixture(&symbols, &strings);
        let names = [b"wanted".to_vec()].into_iter().collect();
        let skip = [tables.tables[0].member.data.as_ptr() as usize].into_iter().collect();
        assert!(tables.references(par, &names, &skip).unwrap().is_empty());
        tables.lookup(par);
        assert!(tables.references(par, &names, &skip).unwrap().is_empty());
    });
}
#[test]
fn users_are_the_recorded_objects_that_spell_a_name_and_unknown_without_every_input() {
    bald_test_support_par::par(|par| {
        let (symbols, strings) = symbols();
        let mut tables = fixture(&symbols, &strings);
        let users = |tables: &Tables<'_>, name: &str| {
            let users = tables.users(par, &[name.as_bytes().to_vec()].into_iter().collect())?;
            Some(users.into_iter().map(|(key, data)| (key, data.to_vec())).collect::<Vec<_>>())
        };
        let selected = vec![("archive(member.o)".to_string(), b"selected".to_vec())];
        assert_eq!(users(&tables, "wanted"), Some(selected.clone()));
        assert_eq!(users(&tables, "defined"), Some(selected));
        assert_eq!(users(&tables, "want"), Some(Vec::new()));
        tables.incomplete = Some("unreadable.o".into());
        assert_eq!(users(&tables, "wanted"), None);
    });
}
#[test]
fn an_unreadable_input_cannot_prove_a_reference_absent() {
    bald_test_support_par::par(|par| {
        let (symbols, strings) = symbols();
        let mut tables = fixture(&symbols, &strings);
        tables.incomplete = Some("unreadable.o".into());
        let names = [b"wanted".to_vec()].into_iter().collect();
        assert!(tables.references(par, &names, &FxHashSet::default()).is_none());
        assert!(tables.lookup.get().is_none());
        tables.lookup(par);
        assert!(tables.references(par, &names, &FxHashSet::default()).is_none());
    });
}
#[test]
fn bounded_reference_names_require_exact_termination_and_match_the_full_index() {
    bald_test_support_par::par(|par| {
        for query in [b"wanted".as_slice(), b"wanted_import_with_a_long_name", b""] {
            let names = [query.to_vec(), query[..query.len() / 2].to_vec()].into_iter().collect();
            for suffix in [b"\0".as_slice(), b"_suffix\0", b""] {
                let mut strings = vec![0];
                strings.extend(query);
                strings.extend(suffix);
                for offset in [1u32, u32::MAX] {
                    let (mut symbols, _) = symbols();
                    symbols.truncate(2 * SYMBOL_SIZE);
                    symbols[SYMBOL_SIZE..SYMBOL_SIZE + 4].copy_from_slice(&offset.to_le_bytes());
                    let tables = fixture(&symbols, &strings);
                    let expected = if offset == 1 && suffix == b"\0" {
                        [query.to_vec()].into_iter().collect()
                    } else {
                        FxHashSet::default()
                    };
                    let skip = FxHashSet::default();
                    assert_eq!(tables.references(par, &names, &skip), Some(expected.clone()));
                    assert!(tables.lookup.get().is_none());
                    tables.lookup(par);
                    assert_eq!(tables.references(par, &names, &skip), Some(expected));
                }
            }
        }
    });
}

#[test]
fn unresolved_names_do_not_stop_archive_provider_selection() {
    bald_test_support_par::par(|par| {
        let (mut symbols, strings) = symbols();
        symbols.truncate(3 * SYMBOL_SIZE);
        symbols[2 * SYMBOL_SIZE + 4] = STB_GLOBAL << 4;
        let mut provider = symbols.clone();
        provider[SYMBOL_SIZE + 6] = 1;
        let tables = fixture(&symbols, &strings);
        let _ = tables.lookup(par);
        let (mut rows, incomplete) = tables.into_parts();
        rows[0].member.name = None;
        rows[1].symtab = &provider;
        rows.push(Table {
            member: Member {
                path: String::new(),
                name: Some("competitor.o"),
                data: b"another provider",
                archive: None,
                recorded: None,
            },
            symtab: &provider,
            strtab: &strings,
            first_global: 1,
        });
        let tables = Tables::new(rows, incomplete);
        assert!(tables.lookup.get().is_none());
        let selected = super::selection::selected::<true>(par, &tables, &[], Default::default()).unwrap();
        assert_eq!(selected, [1].into_iter().collect());
        tables.named(par, name_hash(b"wanted")).count();
        assert_eq!(super::selection::selected::<false>(par, &tables, &[], Default::default()).unwrap(), selected);
    });
}

#[test]
fn a_first_question_about_names_is_answered_as_by_the_index() {
    bald_test_support_par::par(|par| {
        let (symbols, strings) = symbols();
        let cut = &symbols[..symbols.len() - SYMBOL_SIZE];
        let names: FxHashSet<Vec<u8>> = ["wanted", "weak", "local", "defined", "absolute", "want"]
            .into_iter()
            .map(|name| name.as_bytes().to_vec())
            .collect();
        for (first, symtab) in [(1, &symbols[..]), (1, cut), (5, &symbols[..]), (9, cut)] {
            let mut tables = fixture(&symbols, &strings);
            tables.tables[1].symtab = symtab;
            tables.tables[1].first_global = first;
            let ask = || {
                let (found, unreadable) = tables.globals_named(par, &names);
                let mut found: Vec<_> =
                    found.into_iter().map(|(k, g)| (k, g.symbol, g.hash, g.defined, g.weak)).collect();
                found.sort_unstable();
                (found, unreadable)
            };
            let once = ask();
            assert!(tables.lookup.get().is_none());
            assert!(once.0.len() >= 4 && once.0.contains(&(0, 2, name_hash(b"weak"), false, true)));
            assert_eq!(ask(), once);
            assert!(tables.lookup.get().is_some());
        }
    });
}
