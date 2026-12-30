mod common;

use bald_pe_archive_names::ArchiveNames;
use bald_pe_extract_scan::providers::Providers;
use bald_pe_extract_types::{ArchiveSymbols, CachedArchive, ProviderEntries};
use rustc_hash::FxHashMap;
use std::{path::PathBuf, sync::Arc};
#[test]
fn references_choose_forward_provider_and_group_rescans() {
    let mut names = ArchiveNames::default();
    let id = names.intern(b"answer");
    let archives = [0, 2]
        .into_iter()
        .map(|slot| {
            (
                slot,
                CachedArchive {
                    members: Default::default(),
                    lazy_object: false,
                    index: vec![(b"answer".as_slice(), 42)].into(),
                    index_ids: vec![id].into(),
                    sorted_index: Default::default(),
                },
            )
        })
        .collect();
    let paths: Vec<PathBuf> = ["a.a", "main.o", "b.a"].into_iter().map(Into::into).collect();
    let summaries = [Arc::new(ArchiveSymbols { undefined: vec![id], ..Default::default() })];
    let fallback = [Some((0, 42))];
    let providers = |groups: &FxHashMap<usize, u32>, summaries: &[Arc<ArchiveSymbols>], slots: &[usize]| {
        let candidates = Arc::new(Providers::candidates(&archives, &fallback));
        Providers::new(&paths, groups, candidates, &names, summaries, slots).unwrap()
    };
    let forward = providers(&FxHashMap::default(), &summaries, &[1]);
    assert_eq!(forward.resolve(id, &fallback), Some((2, 42)));
    let groups = [(0, 1), (1, 1)].into_iter().collect();
    let grouped = providers(&groups, &summaries, &[1]);
    assert_eq!(grouped.resolve(id, &fallback), Some((0, 42)));
    assert_eq!(grouped.arrival(id, 0), 2, "a backward group member follows its referencing input");
    let selected = providers(&FxHashMap::default(), &[], &[]);
    selected.references_at(&summaries[0], 1, selected.event(1));
    assert_eq!(selected.resolve(id, &fallback), Some((2, 42)));
}
#[test]
fn arrivals_interleave_direct_inputs_and_post_group_rescans() {
    let mut names = ArchiveNames::default();
    let initial = names.intern(b"initial");
    let backward = names.intern(b"backward");
    let paths: Vec<PathBuf> = ["main.o", "a.a", "b.a", "inside.o", "c.a"].into_iter().map(Into::into).collect();
    let groups = (1..paths.len()).map(|slot| (slot, 1)).collect();
    let summaries = [Arc::new(ArchiveSymbols { undefined: vec![initial], ..Default::default() })];
    let providers = Providers::new(&paths, &groups, Default::default(), &names, &summaries, &[0]).unwrap();
    assert_eq!(providers.arrival(initial, 1), 1 << 32, "initial archive load precedes later direct inputs");
    let b = providers.arrival(initial, 2);
    providers.references_at(&ArchiveSymbols { undefined: vec![backward], ..Default::default() }, 2, b);
    assert_eq!(providers.arrival(backward, 1), (1 << 32) + 4, "a rescan follows every first-scan group input");
    assert!(providers.arrival(initial, 4) < providers.arrival(backward, 1));
}
#[test]
fn auto_import_and_native_providers_compete_at_their_scan_positions() {
    let mut names = ArchiveNames::default();
    let public = names.intern(b"value");
    let indirect = names.intern(b"__imp_value");
    let read = [Arc::new(ArchiveSymbols { undefined: vec![public], ..Default::default() })];
    for (inputs, reference, native, import, expected) in [
        (["main.o", "import.a", "native.a"], 0, 2, 1, 1),
        (["native.a", "main.o", "import.a"], 1, 0, 2, 2),
        (["main.o", "native.a", "import.a"], 0, 1, 2, 1),
    ] {
        let paths: Vec<PathBuf> = inputs.into_iter().map(Into::into).collect();
        let fallback = [Some((native, 42)), Some((import, 84))];
        let mut providers =
            Providers::new(&paths, &FxHashMap::default(), Default::default(), &names, &read, &[reference]).unwrap();
        providers.auto_imports(&[(public, indirect)], &fallback);
        assert_eq!(providers.resolve(public, &fallback).unwrap().0, expected, "{paths:?}");
    }
}

#[test]
fn a_repeated_archive_joins_only_its_later_group_occurrence() {
    let paths: Vec<PathBuf> = ["p.a", "user.o", "p.a"].into_iter().map(Into::into).collect();
    let groups = [(2, 1)].into_iter().collect();
    let mut names = ArchiveNames::default();
    let id = names.intern(b"f");
    let archive = || CachedArchive {
        members: Default::default(),
        lazy_object: false,
        index: vec![(b"f".as_slice(), 42)].into(),
        index_ids: vec![id].into(),
        sorted_index: Default::default(),
    };
    let archives = [(0, archive()), (2, archive())].into_iter().collect();
    let summaries = [Arc::new(ArchiveSymbols { undefined: vec![id], ..Default::default() })];
    let fallback = [Some((0, 42))];
    let providers = Providers::new(
        &paths,
        &groups,
        Arc::new(Providers::candidates(&archives, &fallback)),
        &names,
        &summaries,
        &[1],
    )
    .unwrap();
    assert_eq!(providers.event(0), 0);
    assert_eq!(providers.event(2), 2 << 32);
    assert_eq!(providers.resolve(id, &fallback), Some((2, 42)));
}

#[test]
fn live_and_cached_candidate_ranges_expand_repeats_after_direct_providers() {
    let first = common::archive(vec![(b"g", 8), (b"f", 9)], vec![0, 2]);
    // A second definition of f in one library must not become a second candidate.
    let second = common::archive(vec![(b"f", 10), (b"f", 20)], vec![2, 2]);
    let repeat = |archive: &CachedArchive<'static>| CachedArchive {
        index: archive.index.clone(),
        index_ids: archive.index_ids.clone(),
        ..common::archive(vec![], vec![])
    };
    let archives = [
        (4, repeat(&first)),
        (5, repeat(&second)),
        (6, repeat(&second)),
        (0, first),
        (1, second),
        (2, common::archive(vec![(b"g", 11)], vec![0])),
        (3, common::archive(vec![(b"f", 12)], vec![2])),
    ]
    .into_iter()
    .collect();
    let fallback = [Some((0, 8)), None, Some((0, 9))];
    let live = Providers::candidates(&archives, &fallback);
    let entries = vec![(2, (1, 10)), (0, (2, 11)), (2, (3, 12))];
    let repeats = [(0, vec![4]), (1, vec![5, 6])].into_iter().collect();
    let recorded = ProviderEntries { entries, last: vec![2, usize::MAX, 3], again: vec![(1, 2, 20)], repeats };
    let mut cache = None;
    let cached = Providers::cached_candidates(&mut cache, archives.len(), &recorded);
    let reused = Providers::cached_candidates(&mut cache, archives.len(), &recorded);
    assert!(Arc::ptr_eq(&cached, &reused));
    for rows in [&live, cached.as_ref()] {
        assert_eq!(rows.providers(0, fallback[0]).collect::<Vec<_>>(), [(2, 11), (4, 8)]);
        assert_eq!(rows.providers(1, None).next(), None);
        assert_eq!(rows.providers(2, fallback[2]).collect::<Vec<_>>(), [(1, 10), (3, 12), (4, 9), (5, 10), (6, 10)]);
        assert_eq!(rows.providers(3, None).next(), None);
        // The second member of a library, also of one named again.
        for slot in [1, 5, 6] {
            assert_eq!(rows.again(slot, 2).collect::<Vec<_>>(), [20]);
        }
        assert_eq!(rows.again(0, 2).next(), None);
        assert_eq!(rows.again(1, 0).next(), None);
    }
}

/// A repeat that shares its library's index provides what that library
/// does: the same providers as a repeat given its own copy of the index.
#[test]
fn shared_repeats_provide_as_copied_ones() {
    let mut names = ArchiveNames::default();
    let (f, g) = (names.intern(b"f"), names.intern(b"g"));
    let a: Arc<Vec<(&[u8], u64)>> = Arc::new(vec![(b"f", 10), (b"g", 20), (b"f", 30)]);
    let b: Arc<Vec<(&[u8], u64)>> = Arc::new(vec![(b"g", 40)]);
    let (a_ids, b_ids) = (Arc::new(vec![f, g, f]), Arc::new(vec![g]));
    let archive = |index: &Arc<Vec<(&'static [u8], u64)>>, ids: &Arc<Vec<usize>>, share: bool| CachedArchive {
        members: Default::default(),
        lazy_object: false,
        index: if share { index.clone() } else { Arc::new(index.to_vec()) },
        index_ids: ids.clone(),
        sorted_index: Default::default(),
    };
    let fallback = [Some((0, 10)), Some((0, 20))];
    let providers = |share: bool| {
        let archives: FxHashMap<usize, CachedArchive<'static>> = [
            (0, archive(&a, &a_ids, true)),
            (1, archive(&b, &b_ids, true)),
            (3, archive(&a, &a_ids, share)),
            (4, archive(&b, &b_ids, share)),
            (5, archive(&a, &a_ids, share)),
        ]
        .into_iter()
        .collect();
        let candidates = Providers::candidates(&archives, &fallback);
        [f, g].map(|id| {
            let mut all: Vec<_> = candidates.providers(id, fallback[id]).collect();
            all.sort_unstable();
            all
        })
    };
    assert_eq!(providers(true), providers(false));
    assert_eq!(providers(true)[0], [(3, 10), (5, 10)]);
    assert_eq!(providers(true)[1], [(1, 40), (3, 20), (4, 40), (5, 20)]);
}

#[test]
fn restoring_event_zero_does_not_change_natural_order() {
    let paths = ["a.a", "b.a"].map(PathBuf::from);
    let mut events = vec![];
    let providers =
        Providers::new(&paths, &FxHashMap::default(), Default::default(), &ArchiveNames::default(), &[], &[]).unwrap();
    let loaded = providers.loaded(0).unwrap();
    providers.restore_events(&mut events);
    let mut restored = Providers::from_state(providers.into_state());
    restored.restore_events(&mut events);
    let loads = restored.loads();
    assert_eq!(loads.key(1, None), Some((1 << 32, 0)));
    assert_eq!(loads.key(1, Some(loaded)), Some((0, 1)));
    assert_eq!(loads.key(1, bald_pe_extract_scan::providers::LoadOrder::from_raw(loaded.get() + 1)), None);
}
