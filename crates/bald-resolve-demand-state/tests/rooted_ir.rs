use bald_resolve_demand_state::{DemandSlot, FirstSeen};
use bald_resolve_extract_types::demand::Kind;

#[test]
fn only_a_live_strong_ir_demand_supplies_the_rooted_regular_flag() {
    for (name, ir, definition, weak, expected) in [
        ("strong prior IR", 0, usize::MAX, None, 0),
        ("no strong IR / weak declaration", usize::MAX, usize::MAX, None, usize::MAX),
        ("definition before library", 0, 1, None, usize::MAX),
        ("native weak replaces IR", 0, usize::MAX, Some(1), usize::MAX),
        ("IR read after library", 3, usize::MAX, None, usize::MAX),
    ] {
        let mut seen = FirstSeen::new(1);
        seen.record_batch(|batch| {
            batch.file(ir, None, [(DemandSlot(0), Kind::PluginReference)]);
            batch.file(definition, None, [(DemandSlot(0), Kind::WeakDefinition)]);
            if let Some(position) = weak {
                batch.file(position, None, [(DemandSlot(0), Kind::WeakReference)]);
            }
        });
        seen.root_ir_reference(DemandSlot(0), 2);
        assert_eq!(seen.native_references()[0], expected, "{name}");
        assert_eq!(seen.plugin_references(), [ir], "original IR chronology is retained");
    }
}
