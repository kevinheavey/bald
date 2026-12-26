use bald_pe_extract_queue::{Walk, walk};
use bald_pe_extract_steps::{Parsed, Step};
use bald_pe_extract_types::ArchiveSymbols;
use bald_pe_library_index::LibraryIndex;
use std::sync::Arc;

/// The names loaded from a library providing `provided`, for an object that
/// references `undefined` and declares `alternates`.
fn loads(names: usize, undefined: Vec<usize>, alternates: &[(usize, usize)], provided: &[usize]) -> Vec<u64> {
    let object = Parsed {
        symbols: Arc::new(ArchiveSymbols { undefined, ..Default::default() }),
        alternates: (alternates.iter())
            .map(|&(from, to)| (format!("{from:06}").into_bytes().into(), from, to))
            .collect(),
        ..Default::default()
    };
    let entries = provided.iter().map(|&id| (id, (1, id as u64))).collect();
    let library = LibraryIndex { entries, ..Default::default() };
    let plan = Walk {
        symbol_count: names,
        defined: vec![],
        command_line: vec![Step::Object(&object), Step::Library(1)],
        deferred_libraries: &[],
        stage_two: &[],
        fallbacks: true,
        banned: &Default::default(),
        late_exports: &Default::default(),
    };
    let lookups = (|_| Some(&library), |_, _| b"".as_slice());
    let outcome = bald_test_support_par::par(|par| {
        walk(par, plan, lookups, |_, &id, _| {
            let symbols = Arc::new(ArchiveSymbols { defined: vec![id], ..Default::default() });
            Ok(Arc::new(Parsed { symbols, ..Default::default() }))
        })
    });
    let mut loads: Vec<_> = outcome.unwrap().order.iter().map(|member| member.1).collect();
    loads.sort_unstable();
    loads
}

#[test]
fn fallback_chains_load_what_they_end_at() {
    let mut state = 1u32;
    let mut random = |below: usize| {
        state = state.wrapping_mul(0x41c6_4e6d).wrapping_add(0x3039);
        (state >> 16) as usize % below
    };
    for _ in 0..500 {
        let names = 2 + random(12);
        let undefined: Vec<_> = (0..names).filter(|_| random(3) == 0).collect();
        let provided: Vec<_> = (0..names).filter(|_| random(4) == 0).collect();
        // Some names have two fallbacks, and some chains are cycles.
        let alternates: Vec<_> = (0..random(2 * names))
            .map(|_| (random(names), random(names)))
            .filter(|(from, _)| !provided.contains(from))
            .collect();
        let mut expected: Vec<u64> = (undefined.iter())
            .filter_map(|&name| {
                let mut name = name;
                for _ in 0..=names {
                    if provided.contains(&name) {
                        return Some(name as u64);
                    }
                    name = alternates.iter().find(|&&(from, _)| from == name)?.1;
                }
                None
            })
            .collect();
        expected.sort_unstable();
        expected.dedup();
        assert_eq!(loads(names, undefined, &alternates, &provided), expected, "{alternates:?} {provided:?}");
    }
}

#[test]
fn long_unresolved_chains_and_cycles_load_nothing() {
    let names = 20_000;
    for last in [names, 0] {
        let alternates: Vec<_> =
            (0..names).map(|from| (from, if from + 1 == names { last } else { from + 1 })).collect();
        assert!(loads(names + 1, (0..names).collect(), &alternates, &[]).is_empty());
    }
}

/// Each round can set only the last fallback not set yet, or only the one
/// before the last one set.
#[test]
fn chains_against_the_order_of_their_names_are_followed_to_their_end() {
    let names = 60_000;
    let forward: Vec<_> = (0..names).map(|from| (from, from + 1)).collect();
    assert_eq!(loads(names + 1, (0..names).collect(), &forward, &[names]), [names as u64]);
    let backward: Vec<_> = (1..names).map(|from| (from, from - 1)).collect();
    assert_eq!(loads(names, vec![names - 1], &backward, &[0]), [0]);
    let apart: Vec<_> = (0..names).map(|from| (from, names + from)).collect();
    let targets: Vec<_> = (names..2 * names).collect();
    assert_eq!(loads(2 * names, (0..names).collect(), &apart, &targets).len(), names);
}
