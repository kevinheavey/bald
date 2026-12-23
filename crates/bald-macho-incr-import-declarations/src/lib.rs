//! Library load commands observe declarations, including discarded code.
pub mod provider;

use bald_macho_incr_place::place::Mini;
use bald_macho_incr_state::StateView;
use rustc_hash::FxHashMap;

/// Declaration presence includes users dropped by dead stripping.
#[derive(Clone, Copy)]
pub struct Presence {
    before: bool,
    after: bool,
}
impl Presence {
    pub fn after(self) -> bool {
        self.after
    }
    pub fn lost(self) -> bool {
        self.before && !self.after
    }
}
#[test]
fn fallback_only_on_last_declaration_loss() {
    assert_eq!(size_of::<Presence>(), size_of::<(bool, bool)>());
    for (before, after, lost) in [(false, false, false), (true, false, true), (false, true, false), (true, true, false)]
    {
        let presence = Presence { before, after };
        assert_eq!(presence.after(), after);
        assert_eq!(presence.lost(), lost);
    }
}

/// Presence before and after replacing the changed objects. Consult this only
/// for dead-only imports; live reference counters answer the ordinary case.
pub fn library(state: &StateView<'_>, mini: &Mini, ordinal: i64) -> Presence {
    let (mut before, mut after) = (false, false);
    for object in 0..state.object_count() {
        let retained = !mini.old.contains(&object) && !mini.removed.contains(&object);
        for (index, _, _) in state.import_declarations(object) {
            if state.import_at(index).ordinal() == ordinal {
                before = true;
                after |= retained;
            }
        }
        if before && after {
            break;
        }
    }
    // Provider assignments survive dead stripping even when import slots and
    // mini.weak_imports have been restricted to retained relocations.
    after |= mini.import_ordinal.values().any(|provider| provider.raw() == ordinal);
    Presence { before, after }
}

/// Flat binds carry no provider ordinal. Preserve declaration presence and
/// strength while collecting their names for one provider lookup batch.
pub fn flat(state: &StateView<'_>, mini: &Mini) -> FxHashMap<String, bool> {
    let mut declarations = FxHashMap::<String, bool>::default();
    for object in 0..state.object_count() {
        if mini.old.contains(&object) || mini.removed.contains(&object) {
            continue;
        }
        for (index, weak, _) in state.import_declarations(object) {
            let import = state.import_at(index);
            if matches!(import.ordinal(), -2 | -3) {
                declarations.entry(import.name.to_owned()).and_modify(|was_weak| *was_weak &= weak).or_insert(weak);
            }
        }
    }
    for (&name, &weak) in &mini.declared_imports {
        if mini.import_ordinal.get(&name).is_some_and(|ordinal| matches!(ordinal.raw(), -2 | -3)) {
            let name = String::from_utf8_lossy(mini.names.get(name)).into_owned();
            declarations.entry(name).and_modify(|was_weak| *was_weak &= weak).or_insert(weak);
        }
    }
    declarations
}
