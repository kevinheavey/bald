//! Names a patch moves between its own objects, which only they use.
use bald_coff::CoffObject;
use bald_pe_incr_model::Pinned;
use bald_pe_incr_state::state::{State, name_key};
use rustc_hash::FxHashMap;

/// Hand each name in `free` (`bald_pe_incr_pull::given_up`) to the changed
/// object that now defines it. Only the patch's objects use such a name, so
/// it may take a new address: its new object places it as its own (with no
/// jump left behind), and its old object no longer accounts for it, so
/// placing that one later cannot retire the new definition. It is moved
/// (`State::moved`): a unique COMDAT may now hold its one definition. A
/// name no changed object defines, or that leaves or joins an archive
/// member, stays with its old object: placing that one retires it or
/// declines.
pub fn adopt(state: &mut State, objects: &[(usize, CoffObject<'_>)], free: bald_pe_incr_pull::Free) {
    let pins: FxHashMap<u128, Pinned> = free.iter().map(|(_, pin)| (pin.key, pin.clone())).collect();
    let definers = definers(objects, &pins);
    for (old, pin) in free.into_iter().filter(|(_, pin)| definers.contains_key(&pin.key)) {
        let (key, new) = (pin.key, definers[&pin.key]);
        // An archive member's names decide which members a full link pulls
        // in, and in which order: leave those to its old object.
        if state.objects[old].is_member() || state.objects[new].is_member() {
            continue;
        }
        if let Some(detail) = &mut state.objects[old].detail {
            detail.pinned.retain(|p| p.key != key);
        }
        if let Some(detail) = &mut state.objects[new].detail
            && !detail.pinned.iter().any(|p| p.key == key)
        {
            detail.pinned.push(Pinned { thunk_room: 0, ..pin.clone() });
            state.moved.insert(key, pin);
        }
    }
}

/// Each `given_up` name's first definer among the changed `objects`, in one
/// pass: searching the objects per name took ruff's repartitioned units
/// 1.8 s each attempt.
pub fn definers(objects: &[(usize, CoffObject<'_>)], given_up: &FxHashMap<u128, Pinned>) -> FxHashMap<u128, usize> {
    let mut definers = FxHashMap::default();
    if given_up.is_empty() {
        return definers;
    }
    for (index, object) in objects {
        for s in object.symbols.iter() {
            if s.storage_class == bald_coff_types::IMAGE_SYM_CLASS_EXTERNAL && s.section_number > 0 {
                let key = name_key(object.symbol_name(&s));
                if given_up.contains_key(&key) {
                    definers.entry(key).or_insert(*index);
                }
            }
        }
    }
    definers
}
