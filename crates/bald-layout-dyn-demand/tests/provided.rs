use bald_dso_definitions::Map;
use bald_dynamic::SharedObject;
use bald_input_storage::LinkStorage;
use bald_input_types::DsoId;
use bald_layout_dyn_demand::{Demand, DemandState};
use std::collections::BTreeSet;

/// Keeping a library drops what asking it about every demand would drop,
/// whichever side is smaller, and the gathered names answer as the libraries do.
#[test]
fn kept_libraries_settle_the_demands_they_define() {
    let storage = LinkStorage::new();
    let image = bald_test_support_elf_images::shared_image(0x11);
    let names: Vec<Vec<u8>> = (0..40).map(|i| format!("n{i}").into_bytes()).collect();
    let versioned: Vec<Vec<u8>> = (0..40).map(|i| format!("n{i}@@V{}", i % 2).into_bytes()).collect();
    bald_test_support_par::par(|par| {
        let one = SharedObject::parse(par, &storage, "l.so".into(), "l.so", &image, false).unwrap();
        let symbol = **one.defs.get(b"f1").unwrap();
        let dsos: Vec<_> = (0..24usize)
            .map(|i| {
                let mut defs = Map::default();
                for (at, name) in names.iter().enumerate().filter(|(at, _)| (at * 7 + i * 5) % 11 < 1 + i % 9) {
                    let mut symbol = symbol;
                    // A weak definition does not displace a COMMON symbol.
                    symbol.weak = (at + i) % 3 == 0;
                    symbol.version = [None, Some(&b"V0"[..]), Some(b"V1")][(at + i) % 3];
                    defs.insert(name, &*Box::leak(Box::new(symbol)));
                }
                one.with_defs(defs)
            })
            .collect();
        for gather in [false, true] {
            let mut state = DemandState::default();
            for at in 0..8 {
                state.demand(&names[at]).common = at % 2 == 0;
                state.demand(&versioned[at]).regular = true;
            }
            for index in 0..dsos.len() {
                let kept = |name: &[u8], demand: &Demand| {
                    dsos[index]
                        .definition(name)
                        .is_none_or(|symbol| demand.common && !dsos[index].displaces_common(symbol))
                };
                let expected: BTreeSet<Vec<u8>> = (state.unresolved.iter())
                    .filter(|(name, demand)| kept(name, demand))
                    .map(|(name, _)| name.to_vec())
                    .collect();
                assert!(state.keep_library(par, &dsos, index));
                assert_eq!(state.unresolved.keys().map(|name| name.to_vec()).collect::<BTreeSet<_>>(), expected);
                if gather {
                    state.expect_asks(&dsos, usize::MAX);
                }
                for name in names.iter().chain(&versioned) {
                    let defined = dsos[..=index].iter().any(|dso| dso.defs.contains_key(name));
                    assert_eq!(state.is_provided(&dsos, name), defined);
                }
                // New demands, some for names earlier libraries settled.
                for step in 0..4 {
                    let at = (index * 13 + step * 9) % 40;
                    state.demand(&names[at]).common = step == 1;
                    state.dso_demand(&versioned[(at + step) % 40]);
                }
            }
            assert!(state.used_dsos.contains(&DsoId::from_usize_unchecked(0)));
            assert!(state.dso_undefined_generation > 0);
        }
    });
}

/// With `FxHasher`, each was compared with all before it.
#[test]
fn demands_with_one_fx_hash_do_not_make_a_list() {
    // The second word cancels a constant of `FxHasher`'s, and with it the first.
    let name = |i: usize| [format!("{i:08}").as_bytes(), &0xa409_3822_299f_31d0u64.to_le_bytes(), &[b'x'; 17]].concat();
    let names: Vec<_> = (0..300_000).map(name).collect();
    let mut state = DemandState::default();
    names.iter().for_each(|name| state.dso_demand(name));
    assert_eq!(state.dso_undefined_generation, names.len());
}

/// Even an indirect library with no remaining definitions stays in the
/// dependency order. A later one can still answer a demand.
#[test]
fn empty_indirect_libraries_stay_kept() {
    let image = bald_test_support_elf_images::shared_image(0x11);
    let storage = LinkStorage::new();
    let names: [&[u8]; 5] = [b"a", b"b", b"c", b"d", b"e"];
    let order = [3, 0, 4, 1, 2];
    bald_test_support_par::par(|par| {
        let one = SharedObject::parse(par, &storage, "l.so".into(), "l.so", &image, false).unwrap();
        let symbol = *one.defs.get(b"f1").unwrap();
        for mask in 0..1 << names.len() {
            let dsos: Vec<_> = names
                .iter()
                .enumerate()
                .map(|(i, &name)| {
                    let mut defs = Map::default();
                    if mask & (1 << i) != 0 {
                        defs.insert(name, symbol);
                    }
                    let mut dso = one.with_defs(defs);
                    dso.indirect = i != 0 && i != 1;
                    dso
                })
                .collect();
            // Gather after each possible prefix, or keep asking directly.
            for gather in 0..=order.len() {
                let mut state = DemandState::default();
                for name in names {
                    state.dso_demand(name);
                }
                for (step, &index) in order.iter().enumerate() {
                    let prefix = &order[..=step];
                    assert!(state.keep_library(par, &dsos, index));
                    if step == gather {
                        state.expect_asks(&dsos, usize::MAX);
                    }
                    state.dso_demand(names[index]);
                    assert!(!state.keep_library(par, &dsos, index));
                    assert_eq!(state.used_dsos.len(), prefix.len());
                    assert!(state.kept.iter().all(|id| state.used_dsos.contains(id)));
                    assert!(state.kept.iter().map(|id| id.index()).eq(prefix.iter().copied()));
                    for name in names {
                        let found = prefix.iter().any(|&i| dsos[i].defs.contains_key(name));
                        assert_eq!(state.is_provided(&dsos, name), found);
                        assert_eq!(state.unresolved.contains_key(name), !found);
                    }
                }
            }
        }
    });
}
