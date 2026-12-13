use bald_resolve_demand_state::{FirstSeen, catalog::Names};
use bald_resolve_extract_types::demand::{Kind, plugin_references};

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
