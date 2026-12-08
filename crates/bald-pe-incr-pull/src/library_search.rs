//! lld-link follows link.exe's library search order (LLD #193627): a library
//! member's unresolved reference is searched for in its own library first,
//! then in the libraries after it, then from the start of the command line,
//! and a name a member loaded meanwhile defines pulls nothing. A patch takes
//! each needed name's first definer in link order, all at once. That is the
//! full link's choice when a command-line object needs the name and only one
//! member it pulls defines it, or when a library member needs a name only
//! one library defines; otherwise the patch links in full.
use crate::{defined_keys, needed_keys};
use bald_coff::CoffObject;
use bald_coff_types::IMAGE_SYM_CLASS_EXTERNAL;
use bald_pe_incr_state::state::{State, name_key};
use rustc_hash::{FxHashMap, FxHashSet};

/// The names library members among `objects` need that neither the image
/// nor `objects` define, imports included.
fn member_needs(state: &State, objects: &[(usize, CoffObject<'_>)]) -> FxHashSet<u128> {
    let members: Vec<_> = (objects.iter())
        .filter(|(index, _)| {
            let name = state.objects[*index].name.as_str();
            state.archives.iter().any(|(path, _)| name.strip_prefix(path.as_str()).is_some_and(|m| m.starts_with('(')))
        })
        .collect();
    if members.is_empty() {
        return FxHashSet::default();
    }
    let defined: FxHashSet<u128> = objects.iter().flat_map(|(_, object)| defined_keys(object)).collect();
    let mut needs = FxHashSet::default();
    for (_, object) in members {
        for symbol in &object.symbols {
            if symbol.section_number != 0 || symbol.storage_class != IMAGE_SYM_CLASS_EXTERNAL || symbol.value != 0 {
                continue;
            }
            let key = name_key(object.symbol_name(symbol));
            if (state.resolve_key(key).is_none() || state.weak_default(key)) && !defined.contains(&key) {
                needs.insert(key);
            }
        }
    }
    needs
}

/// Whether a library member among `objects` needs a name, so that the patch
/// must look at the archives (`searched_elsewhere`).
pub fn members_need(state: &State, objects: &[(usize, CoffObject<'_>)]) -> bool {
    !member_needs(state, objects).is_empty()
}

/// Why a patch must link in full: a library member needs a name several
/// libraries define, so a full link may take it from another library.
pub fn searched_elsewhere(
    state: &State,
    archives: &[(&str, bald_coff_archive::Archive<'_>)],
    objects: &[(usize, CoffObject<'_>)],
) -> Option<String> {
    let needs = member_needs(state, objects);
    if needs.is_empty() {
        return None;
    }
    let mut library = FxHashMap::default();
    for (at, (path, archive)) in archives.iter().enumerate() {
        for &(name, _) in &archive.index {
            let key = name_key(name);
            if needs.contains(&key) && *library.entry(key).or_insert(at) != at {
                return Some(format!("a library member needs a name that {path} and an earlier library define"));
            }
        }
    }
    None
}

/// Why a patch must link in full: two of the members `pulls` names (as
/// `next` returns them) define one needed name, and a full link loads the
/// second only if something else needs it.
pub fn pulled_twice(
    state: &State,
    objects: &[(usize, CoffObject<'_>)],
    given_up: &FxHashMap<u128, bald_pe_incr_model::Pinned>,
    pulls: &[(String, &[u8])],
) -> Option<String> {
    if pulls.len() < 2 {
        return None;
    }
    let needed = needed_keys(state, objects, given_up);
    let mut seen = FxHashSet::default();
    for (name, body) in pulls {
        let object = CoffObject::parse(name.clone(), body).ok()?;
        for key in defined_keys(&object).into_iter().filter(|key| needed.contains(key)) {
            if !seen.insert(key) {
                return Some(format!("{name} defines a name another member pulled in for it defines"));
            }
        }
    }
    None
}
