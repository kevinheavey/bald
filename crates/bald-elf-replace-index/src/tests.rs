use super::{Global, Lookup, Symbols, name_hash};
use bald_elf_replace_elf::Symbol;
use bald_elf_types::{STB_GLOBAL, STB_LOCAL, STB_WEAK};
use std::cell::OnceCell;

fn global(hash: u64, symbol: u32, defined: bool, weak: bool) -> Global {
    Global { hash, symbol, defined, weak }
}

fn fixture() -> Lookup {
    Lookup {
        globals: vec![
            vec![global(7, 0, true, false)],
            vec![global(7, 1, false, false), global(9, 2, true, true), global(7, 3, true, true)],
            vec![global(7, 4, true, false), global(9, 5, true, false), global(11, 6, true, false)],
        ],
        archives: vec![false, true, true],
        unreadable: Vec::new(),
        index: OnceCell::new(),
        providers: OnceCell::new(),
    }
}

#[test]
fn first_archive_provider_keeps_weak_definitions_and_hash_collision_order() {
    let lookup = fixture();
    assert_eq!(lookup.provider(7), Some(1));
    assert_eq!(lookup.provider(9), Some(1));
    assert_eq!(lookup.provider(11), Some(2));
    assert_eq!(lookup.provider(99), None);
    assert!(lookup.index.get().is_none());
}

#[test]
fn selection_reuses_a_full_index_and_later_name_queries_keep_every_global() {
    bald_test_support_par::par(|par| {
        let cold = fixture();
        let warm = fixture();
        let expected: Vec<_> = warm.named(par, 7).map(|(k, g)| (k, g.symbol, g.defined, g.weak)).collect();
        assert_eq!(expected, vec![(0, 0, true, false), (1, 1, false, false), (1, 3, true, true), (2, 4, true, false)]);
        for hash in [7, 9, 11, 99] {
            assert_eq!(cold.provider(hash), warm.provider(hash));
        }
        assert!(cold.index.get().is_none());
        assert!(warm.providers.get().is_none());
        assert_eq!(cold.named(par, 7).map(|(k, g)| (k, g.symbol, g.defined, g.weak)).collect::<Vec<_>>(), expected);
        assert_eq!(cold.provider(7), Some(1));
    });
}

#[test]
fn compact_providers_match_sorted_lookup_across_duplicates_and_missing_names() {
    bald_test_support_par::par(|par| {
        for seed in 0..32 {
            let make = || {
                let globals = (0..18)
                    .map(|k| {
                        (0..37)
                            .map(|at| {
                                global(
                                    (k * 13 + at * 7 + seed) % 17,
                                    at as u32,
                                    (k + at + seed) % 3 != 0,
                                    (at + seed) % 2 == 0,
                                )
                            })
                            .collect()
                    })
                    .collect();
                Lookup {
                    globals,
                    archives: (0..18).map(|k| (k + seed) % 4 != 0).collect(),
                    unreadable: Vec::new(),
                    index: OnceCell::new(),
                    providers: OnceCell::new(),
                }
            };
            let compact = make();
            let sorted = make();
            sorted.named(par, 0).count();
            for hash in 0..20 {
                assert_eq!(compact.provider(hash), sorted.provider(hash), "seed={seed}, hash={hash}");
            }
            assert!(compact.index.get().is_none());
            assert!(sorted.providers.get().is_none());
        }
    });
}

#[test]
fn reading_globals_keeps_symbol_positions_weak_uses_and_invalid_name_filtering() {
    bald_test_support_par::par(|par| {
        let mut symbols = Vec::new();
        for (name, binding, section) in
            [(0, STB_LOCAL, 0), (1, STB_LOCAL, 1), (1, STB_WEAK, 0), (5, STB_GLOBAL, 1), (99, STB_GLOBAL, 1)]
        {
            symbols.extend(Symbol { name, info: binding << 4, shndx: section, ..Default::default() }.encode());
        }
        let lookup = Lookup::new(par.into_iter([Symbols {
            symtab: &symbols,
            strtab: b"\0ref\0def\0",
            first_global: 1,
            archive: true,
        }]));
        assert!(lookup.unreadable.is_empty());
        assert_eq!(
            lookup.globals[0].iter().map(|g| (g.symbol, g.defined, g.weak)).collect::<Vec<_>>(),
            vec![(2, false, true), (3, true, false)]
        );
        assert_eq!(lookup.provider(name_hash(b"ref")), None);
        assert_eq!(lookup.provider(name_hash(b"def")), Some(0));
        assert_eq!(lookup.named(par, name_hash(b"ref")).next().unwrap().1.symbol, 2);
    });
}

#[test]
fn named_preserves_order_across_empty_and_uneven_tables() {
    let one = rayon::ThreadPoolBuilder::new().num_threads(1).build().unwrap();
    let order = |par: &bald_par::Par| {
        let mut lookup = fixture();
        lookup.globals.clear();
        lookup.archives.clear();
        assert_eq!(lookup.named(par, 0).count(), 0);

        let mut lookup = fixture();
        let count = 32_769;
        lookup.globals = vec![
            vec![],
            (0..count).map(|i| global(u64::from(i % 31), i, true, false)).collect(),
            vec![],
            vec![global(3, 42, true, false)],
            vec![],
        ];
        lookup.archives = vec![false; 5];
        for hash in 0..31 {
            let first = (hash..count).step_by(31).map(|i| (1, i));
            let last = (hash == 3).then_some((3, 42));
            assert!(lookup.named(par, hash.into()).map(|(k, g)| (k, g.symbol)).eq(first.chain(last)));
        }
    };
    // One thread fills the index in another way.
    bald_test_support_par::install(&one, order);
    bald_test_support_par::par(order);
}

#[test]
fn both_ordinals_survive_a_collision_at_the_largest_hash() {
    let mut rows = [
        super::key(u64::MAX, u32::MAX, 1),
        super::key(u64::MAX, 1, u32::MAX),
        super::key(0, u32::MAX, u32::MAX),
        super::key(u64::MAX, u32::MAX, u32::MAX),
        super::key(u64::MAX - 1, 0, 0),
    ];
    rows.sort_unstable();
    let index = super::SortedIndex(rows);
    let last = u32::MAX as usize;
    assert!(super::matching(&index, u64::MAX).eq([(1, last), (last, 1), (last, last)]));
    assert!(super::matching(&index, 0).eq([(last, last)]));
    assert_eq!(super::matching(&index, 1).next(), None);
}
