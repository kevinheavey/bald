use bald_input_storage::LinkStorage;
use bald_layout_merge_types::{FragMap, LazyFrags, MergeFrag, OutputSectionId};
use bald_parallel_write::SeededOnce;
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::sync::atomic::{AtomicUsize, Ordering};

#[test]
fn poisoned_radix_storage_never_exposes_seed_as_a_value() {
    let slot = SeededOnce::new(0x1234u64);
    let calls = AtomicUsize::new(0);
    assert!(
        catch_unwind(AssertUnwindSafe(|| slot.get_or_init(|seed| {
            assert_eq!(seed, 0x1234);
            panic!("radix construction failed before publication")
        })))
        .is_err()
    );
    for _ in 0..3 {
        assert_eq!(slot.get(), None);
        assert!(
            catch_unwind(AssertUnwindSafe(|| slot.get_or_init(|_| {
                calls.fetch_add(1, Ordering::Relaxed);
                99
            })))
            .is_err()
        );
    }
    assert_eq!(calls.load(Ordering::Relaxed), 0);
    assert_eq!(SeededOnce::new(0x1234u64).get_or_init(|s| s + 1), 0x1235);
}

#[test]
fn failed_fragments_remain_failed_through_both_lookup_routes_and_threads() {
    for compact in [false, true] {
        let storage = LinkStorage::new();
        let lazy = LazyFrags::new(1, None, || panic!("fragment construction failed"));
        // SAFETY: the closure captures no data accessed during destruction.
        let lazy = unsafe { storage.retain_borrowed(lazy) };
        let map = FragMap::lazy(&storage, OutputSectionId::from_u32(0), lazy, compact, true);
        std::thread::scope(|scope| {
            for _ in 0..4 {
                let map = &map;
                let lazy = &lazy;
                scope.spawn(move || {
                    for _ in 0..3 {
                        assert!(catch_unwind(AssertUnwindSafe(|| lazy.get())).is_err());
                        assert!(catch_unwind(AssertUnwindSafe(|| map.map_offset(0))).is_err());
                        assert!(catch_unwind(AssertUnwindSafe(|| map.prepare_offset_map())).is_err());
                    }
                });
            }
        });
    }
}

#[test]
fn concurrent_lazy_publication_matches_eager_maps_and_duplicates() {
    for compact in [false, true] {
        let storage = LinkStorage::new();
        let fragments: Vec<_> =
            (0..70_000u32).map(|i| MergeFrag { in_off: i, out_off: i * 3, len: 1, owned: true, shard: 0 }).collect();
        let calls = AtomicUsize::new(0);
        let lazy = LazyFrags::new(fragments.len(), Some(fragments[0]), || {
            calls.fetch_add(1, Ordering::Relaxed);
            (&fragments, None)
        });
        // SAFETY: the closure captures no data accessed during destruction.
        let lazy = unsafe { storage.retain_borrowed(lazy) };
        let map = FragMap::lazy(&storage, OutputSectionId::from_u32(0), lazy, compact, true);
        let duplicate = map.duplicate(&storage);
        assert_eq!(map.fragment_count(), fragments.len());
        assert_eq!(map.first_fragment().unwrap().out_off, 0);
        assert_eq!(calls.load(Ordering::Relaxed), 0);
        let eager = FragMap::new(&storage, OutputSectionId::from_u32(0), &fragments, compact);
        std::thread::scope(|scope| {
            for map in [&map, &duplicate, &map, &duplicate] {
                let eager = &eager;
                scope.spawn(move || {
                    let prepared = map.prepare_offset_map();
                    for offset in (0..70_003).step_by(31).chain([69_999, 70_000, 70_001, u64::MAX]) {
                        let expected = eager.map_offset(offset).ok();
                        assert_eq!(map.map_offset(offset).ok(), expected);

                        assert_eq!(map.map_offset_prepared(prepared, offset).ok(), expected);
                    }
                });
            }
        });
        assert_eq!(calls.load(Ordering::Relaxed), 1);
    }
}

#[test]
fn eager_empty_tables_are_rejected_before_any_lookup() {
    for compact in [false, true] {
        let storage = LinkStorage::new();
        assert!(
            catch_unwind(AssertUnwindSafe(|| FragMap::new(&storage, OutputSectionId::from_u32(0), &[], compact,)))
                .is_err()
        );
    }
}

#[test]
fn prepared_lookups_bound_final_labels_and_reject_invalid_buckets() {
    use bald_merge_radix::PreparedOffsetMap;
    let storage = LinkStorage::new();
    let fragments = [MergeFrag { in_off: 3, out_off: 42, len: 5, owned: true, shard: 0 }];
    for compact in [true, false] {
        let map = FragMap::new(&storage, OutputSectionId::from_u32(0), &fragments, compact);
        let lookup = map.prepare_lookup();
        for (offset, expected) in [(2, None), (3, Some(42)), (7, Some(46)), (8, Some(47)), (9, None), (u64::MAX, None)]
        {
            assert_eq!(lookup.map_offset(offset).ok(), expected);
        }
        for invalid in [PreparedOffsetMap::EMPTY, PreparedOffsetMap::wide(&[1]), PreparedOffsetMap::compact(&[2], &[0])]
        {
            assert!(map.map_offset_prepared(invalid, 3).is_err());
        }
    }
}

#[test]
fn dense_fragment_searches_match_each_offset_across_partial_groups() {
    for count in 508u32..=524 {
        let storage = LinkStorage::new();
        let mut end = 0u32;
        let fragments: Vec<_> = (0..count)
            .map(|i| {
                let len = 1 + (i * 11) % 7;
                let fragment = MergeFrag { in_off: end, out_off: i * 32, len, owned: true, shard: 0 };
                end += len;
                fragment
            })
            .collect();
        for compact in [false, true] {
            let map = FragMap::new(&storage, OutputSectionId::from_u32(0), &fragments, compact);
            let lookup = map.prepare_lookup();
            for f in &fragments {
                for delta in 0..f.len {
                    assert_eq!(lookup.map_offset(u64::from(f.in_off + delta)).unwrap(), u64::from(f.out_off + delta));
                }
            }
            let last = fragments.last().unwrap();
            assert_eq!(lookup.map_offset(u64::from(end)).unwrap(), u64::from(last.out_off + last.len));
            assert!(lookup.map_offset(u64::from(end) + 1).is_err());
        }
    }
}
