use bald_resolve_demand_state::FirstSeen;
use bald_resolve_extract_types::demand::{DemandSlot, Kind};

#[test]
fn late_weak_batches_and_reused_histories_remain_separate() {
    let mut seen = FirstSeen::new(2);
    seen.record_batch(|batch| {
        batch.file(1, None, [(DemandSlot(0), Kind::PluginReference)]);
        batch.file(4, None, [(DemandSlot(1), Kind::WeakReference)]);
        batch.file(7, None, [(DemandSlot(0), Kind::WeakReference)]);
    });
    assert!(!seen.replaced_ir(DemandSlot(0), 6, 9));
    seen.record_batch(|batch| batch.file(5, None, [(DemandSlot(0), Kind::WeakReference); 2]));
    assert!(seen.replaced_ir(DemandSlot(0), 6, 9));
    assert_eq!(seen.weak_references(), [(0, 5), (0, 7), (1, 4)]);
    seen.forget_inputs();
    assert!(seen.weak_references().is_empty());
    assert!(seen.plugin_references().is_empty());
    let generated = bald_resolve_demand_state::PluginRescan {
        inputs: 0..1,
        boundary: 2,
        names: vec![],
        original: Default::default(),
    };
    seen.record_batch(|batch| batch.file(0, Some(&generated), [(DemandSlot(1), Kind::PluginReference)]));
    assert_eq!(seen.native_references(), [usize::MAX, 2]);
    assert!(seen.plugin_references().is_empty());
}

#[test]
fn interrupted_writes_leave_weak_referrers_queryable() {
    let mut seen = FirstSeen::new(2);
    let interrupted = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        seen.record_batch(|batch| {
            batch.file(1, None, [(DemandSlot(0), Kind::PluginReference)]);
            batch.file(3, None, [(DemandSlot(1), Kind::WeakReference), (DemandSlot(0), Kind::WeakReference)]);
            panic!("aborted input scan");
        });
    }));
    assert!(interrupted.is_err());
    assert_eq!(seen.weak_references(), [(0, 3), (1, 3)]);
    assert!(seen.replaced_ir(DemandSlot(0), 4, 8));
}

#[test]
fn native_weak_replacement_respects_the_original_library_read() {
    let mut seen = FirstSeen::new(2);
    seen.record_batch(|batch| {
        batch.file(1, None, [(DemandSlot(0), Kind::PluginReference)]);
        batch.file(5, None, [(DemandSlot(1), Kind::PluginReference)]);
        batch.file(3, None, [(DemandSlot(0), Kind::WeakReference)]);
        batch.file(6, None, [(DemandSlot(1), Kind::WeakReference)]);
    });
    assert!(seen.replaced_ir(DemandSlot(0), 4, 8));
    // A weak referrer after the initial library read cannot undo that read,
    // even when the library and weak input share a later group boundary.
    assert!(!seen.replaced_ir(DemandSlot(0), 2, 8));
    // IR first arriving inside the group observes its remaining inputs.
    assert!(seen.replaced_ir(DemandSlot(1), 4, 8));
    assert!(!seen.replaced_ir(DemandSlot(1), 4, 6));
    // A native strong referrer is not replaced by a later IR reference.
    seen.record_batch(|batch| batch.file(2, None, [(DemandSlot(1), Kind::Reference)]));
    assert!(!seen.replaced_ir(DemandSlot(1), 4, 8));
    // An already weak name upgraded by the IR keeps its new nonweak flag.
    seen.forget_inputs();
    seen.record_batch(|batch| {
        batch.file(1, None, [(DemandSlot(0), Kind::PluginReference)]);
        batch.file(0, None, [(DemandSlot(0), Kind::WeakReference)]);
    });
    assert!(!seen.replaced_ir(DemandSlot(0), 4, 8));
    assert!(!FirstSeen::new(1).replaced_ir(DemandSlot(0), 4, 8));
}
