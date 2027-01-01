use bald_pe_image_layout::symbols::{Symbols, resolve_absolute_aliases};
use bald_pe_names::names::NameMap;
use bald_pe_write_plan::Def;
use rustc_hash::{FxHashMap, FxHashSet};

#[test]
fn absolute_alias_chains_keep_definition_strength_and_coff_precedence() {
    let out = bald_pe_write_plan::Placement::default().out;
    let section = Def::synthetic(0x1000, out);
    let mut definitions = bald_test_support_par::par(|par| {
        NameMap::from_groups(par, &[vec![(b"section".as_slice(), section), (b"strong_section", section)]], |_, _| {})
    });
    let mut absolutes: FxHashMap<&[u8], u64> =
        [(b"constant".as_slice(), 42), (b"strong_absolute", 7)].into_iter().collect();
    let weak = [
        (b"weak".as_slice(), b"constant".as_slice()),
        (b"strong_absolute", b"section"),
        (b"strong_section", b"constant"),
    ];
    let alternate = [
        (b"chain".as_slice(), b"middle".as_slice()),
        (b"middle", b"weak"),
        (b"weak", b"section"),
        (b"cycle_a", b"cycle_b"),
        (b"cycle_b", b"cycle_a"),
    ];
    bald_test_support_par::par(|par| {
        resolve_absolute_aliases(par, &mut definitions, &mut absolutes, &weak, &alternate, &weak.into_iter().collect())
    });
    for name in [b"weak".as_slice(), b"middle", b"chain"] {
        assert_eq!(absolutes.get(name), Some(&42));
        assert!(!definitions.contains_key(name));
    }
    assert_eq!(absolutes.get(b"strong_absolute".as_slice()), Some(&7));
    assert_eq!(definitions.get(b"strong_section").unwrap().rva, 0x1000);
    assert!(!absolutes.contains_key(b"cycle_a".as_slice()));
}

#[test]
fn replacing_an_input_definition_invalidates_cached_pdb_publics() {
    let out = bald_pe_write_plan::Placement::default().out;
    let mut symbols = Symbols {
        unresolved: FxHashSet::default(),
        null_weak: Default::default(),
        local_import_publics: Vec::new(),
        alias_publics: Vec::new(),
        absolutes: FxHashMap::default(),
        definitions: bald_test_support_par::par(|par| {
            NameMap::from_groups(par, &[vec![(b"input".as_slice(), Def::from_input(1, out, 0, 1))]], |_, _| {})
        }),
        local_rvas: Default::default(),
        public_sources: Some(vec![vec![1]]),
        warnings: Vec::new(),
        short_aliases: [None, None],
    };
    symbols.replace_definition(b"new", Def::synthetic(2, out));
    assert_eq!(symbols.public_sources, Some(vec![vec![1]]));
    symbols.replace_definition(b"input", Def::synthetic(3, out));
    assert!(symbols.public_sources.is_none());
    assert_eq!(symbols.definitions.get(b"input").unwrap().rva, 3);
}

fn resolve<'a>(
    base: &[(&'a [u8], u64)],
    constants: &[(&'a [u8], u64)],
    alternate: &[(&'a [u8], &'a [u8])],
    resolve: impl FnOnce(&mut NameMap<'a, Def>, &mut FxHashMap<&'a [u8], u64>),
) -> Vec<(Option<u64>, Option<u64>)> {
    let out = bald_pe_write_plan::Placement::default().out;
    let base = base.iter().map(|&(name, rva)| (name, Def::synthetic(rva, out))).collect::<Vec<_>>();
    let mut definitions = bald_test_support_par::par(|par| NameMap::from_groups(par, &[base], |_, _| {}));
    let mut absolutes = constants.iter().copied().collect();
    resolve(&mut definitions, &mut absolutes);
    let result = |name| (definitions.get(name).map(|definition| definition.rva), absolutes.get(name).copied());
    alternate.iter().map(|&(name, _)| result(name)).collect()
}

/// A name with several fallbacks takes the one that resolves first, pass after pass.
#[test]
fn long_alias_chains_resolve_as_repeated_passes_would() {
    let names: Vec<_> = (0..40).map(|i| format!("n{i}").into_bytes()).collect();
    let mut state = 1u32;
    let mut random = |below: usize| {
        state = state.wrapping_mul(0x41c6_4e6d).wrapping_add(0x3039);
        (state >> 16) as usize % below
    };
    for _ in 0..300 {
        let mut alternate: Vec<(&[u8], &[u8])> = Vec::new();
        // Mostly chains listed from their far end, which take many passes.
        for at in 3..names.len() {
            alternate.push((&names[at], &names[if random(6) == 0 { random(names.len()) } else { at - 1 - random(2) }]));
        }
        for _ in 0..10 {
            alternate.push((&names[random(names.len())], &names[random(names.len())]));
        }
        alternate.reverse();
        let base = [(names[0].as_slice(), 1), (&names[1], 2)];
        let constants = [(names[2].as_slice(), 3)];
        let expected = resolve(&base, &constants, &alternate, |definitions, absolutes| {
            loop {
                let mut changed = false;
                for &(name, fallback) in &alternate {
                    if definitions.contains_key(name) || absolutes.contains_key(name) {
                        continue;
                    }
                    if let Some(definition) = definitions.get(fallback).copied() {
                        definitions.insert(name, definition);
                        changed = true;
                    } else if let Some(&value) = absolutes.get(fallback) {
                        absolutes.insert(name, value);
                        changed = true;
                    }
                }
                if !changed {
                    break;
                }
            }
        });
        let resolved = resolve(&base, &constants, &alternate, |definitions, absolutes| {
            bald_test_support_par::par(|par| {
                resolve_absolute_aliases(par, definitions, absolutes, &[], &alternate, &FxHashMap::default())
            });
        });
        assert_eq!(resolved, expected);
    }
}

#[test]
fn an_alias_chain_listed_from_its_far_end_resolves() {
    let names: Vec<_> = (0..=100_000).map(|i| format!("n{i}").into_bytes()).collect();
    let alternate: Vec<_> = names.windows(2).map(|pair| (pair[0].as_slice(), pair[1].as_slice())).collect();
    let end = [(names[100_000].as_slice(), 7)];
    let resolved = resolve(&end, &[], &alternate, |definitions, absolutes| {
        bald_test_support_par::par(|par| {
            resolve_absolute_aliases(par, definitions, absolutes, &[], &alternate, &FxHashMap::default())
        });
    });
    assert!(resolved.iter().all(|&resolved| resolved == (Some(7), None)));
}
