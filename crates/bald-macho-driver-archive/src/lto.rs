//! Shared native/IR member selection and Objective-C read priorities.
use bald_macho_names::NameId;
use rustc_hash::FxHashSet;
#[derive(Default)]
pub struct Symbols {
    pub defined: Vec<NameId>,
    pub undefined: Vec<NameId>,
}

/// Rewrite only -ObjC archive ranks: classes are read before categories.
pub fn classes_first(state: &mut bald_macho_load_types::LoadedState<'_>, bitcode: Vec<(usize, bool)>) {
    let Some(order) = &mut state.input_order else { return };
    let groups: FxHashSet<_> = bitcode.iter().filter_map(|(data, _)| order.get(data).map(|p| p.0)).collect();
    let mut classes: FxHashSet<_> = bitcode.into_iter().filter_map(|(data, class)| class.then_some(data)).collect();
    for object in &state.objects {
        let data = object.data.as_ptr() as usize;
        if order.get(&data).is_some_and(|p| groups.contains(&p.0)) && super::has_objc_class(object) {
            classes.insert(data);
        }
    }
    // Retain each phase's original member rank without sorting the map.
    const AFTER_CLASSES: usize = 1usize << (usize::BITS - 1);
    for (&data, position) in order.iter_mut() {
        if groups.contains(&position.0) {
            position.1 = (position.1 & !AFTER_CLASSES) | if classes.contains(&data) { 0 } else { AFTER_CLASSES };
        }
    }
}
