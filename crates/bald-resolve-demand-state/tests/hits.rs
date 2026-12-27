use bald_resolve_demand_state::{FirstSeen, catalog::Names};
use bald_resolve_extract_types::demand::{Kind, plugin_references};

#[test]
fn large_catalog_preserves_key_order_and_existing_slots_at_each_width() {
    let key = |n: u64| (n.wrapping_mul(0x9e37_79b9_7f4a_7c15), 3);
    let lists = [
        (0..10_000).map(key).collect::<Vec<_>>(),
        Vec::new(),
        (500..10_500).rev().map(key).collect(),
        vec![key(17), (key(17).0, 5), key(17)],
    ];
    for workers in [1, 4] {
        let pool = rayon::ThreadPoolBuilder::new().num_threads(workers).build().unwrap();
        let mut names = Names::new(20_003, 10_000, false);
        let old = names.insert(key(17).0, 5);
        let slots = bald_test_support_par::install(&pool, |par| names.insert_all(par, &lists));
        assert_eq!(names.slot_count(), 10_501);
        assert_eq!(slots[3], [slots[0][17], old, slots[0][17]]);
        assert_ne!(slots[0][17], old);
        assert_eq!(slots.len(), lists.len());
        for (positions, list) in slots.iter().zip(&lists) {
            assert_eq!(positions.len(), list.len());
            for (&slot, &(confirm, len)) in positions.iter().zip(list) {
                assert_eq!(names.find(confirm, len).unwrap().0, slot);
            }
        }
    }
}

#[test]
fn shuffled_native_and_plugin_hits_keep_their_catalog_slots() {
    let mut names = Names::new(2, 2, true);
    names.insert(99, 1);
    names.insert(12, 1);
    let a = names.find(99, 1).unwrap();
    let b = names.find(12, 1).unwrap();
    let mut plugin = [(b, Kind::Reference), (a, Kind::WeakReference)];
    plugin_references(&mut plugin);
    let mut seen = FirstSeen::new(2);
    seen.record_batch(|batch| {
        batch.file(9, None, [(b, Kind::WeakReference), (a, Kind::Reference)]);
        batch.file(7, None, plugin);
        batch.file(5, None, [(a, Kind::StrongDefinition), (b, Kind::Common)]);
        batch.file(3, None, [(b, Kind::WeakReference), (a, Kind::Reference)]);
    });
    assert_eq!(seen.native_references(), [3, usize::MAX]);
    assert_eq!(seen.plugin_references(), [usize::MAX, 7]);
    assert_eq!(seen.weak_references(), [(1, 3), (1, 9)]);
    assert_eq!(seen.strong_definition(a), 5);
    assert_eq!(seen.common(b), 5);
}
