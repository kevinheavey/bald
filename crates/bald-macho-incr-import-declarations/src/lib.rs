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

/// Whether the changed objects held the last declarations of the import at
/// `index`. A name bound by special lookup names no library, so this stands
/// in for [`library`]: its library may have lost its last user.
pub fn name_lost(state: &StateView<'_>, mini: &Mini, index: usize) -> bool {
    let mut before = false;
    for object in 0..state.object_count() {
        if state.import_declarations(object).any(|(declared, _, _)| declared == index) {
            if !mini.old.contains(&object) && !mini.removed.contains(&object) {
                return false;
            }
            before = true;
        }
    }
    let name = mini.names.find(state.import_at(index).name.as_bytes());
    before
        && !name
            .is_some_and(|name| mini.import_ordinal.contains_key(&name) || mini.declared_imports.contains_key(&name))
}

/// The imports of a library, or of a special lookup, that `wanted` accepts by
/// ordinal, and whether every remaining declaration is weak. Discarded code
/// counts, as it does in a full link's library load policy.
pub fn remaining(state: &StateView<'_>, mini: &Mini, wanted: impl Fn(i64) -> bool) -> FxHashMap<String, (i64, bool)> {
    let mut declarations = FxHashMap::<String, (i64, bool)>::default();
    // Whether each import has a weak and a strong declaration.
    let mut declared = vec![(false, false); state.imports().count()];
    for object in 0..state.object_count() {
        if mini.old.contains(&object) || mini.removed.contains(&object) {
            continue;
        }
        for (index, weak, _) in state.import_declarations(object) {
            if weak {
                declared[index].0 = true;
            } else {
                declared[index].1 = true;
            }
        }
    }
    for (import, (weak, strong)) in state.imports().zip(declared) {
        if (weak || strong) && wanted(import.ordinal()) {
            declarations.insert(import.name.to_owned(), (import.ordinal(), !strong));
        }
    }
    for (&name, &weak) in &mini.declared_imports {
        if let Some(ordinal) = mini.import_ordinal.get(&name).map(|ordinal| ordinal.raw()).filter(|&raw| wanted(raw)) {
            let name = String::from_utf8_lossy(mini.names.get(name)).into_owned();
            declarations.entry(name).and_modify(|(_, was_weak)| *was_weak &= weak).or_insert((ordinal, weak));
        }
    }
    declarations
}
