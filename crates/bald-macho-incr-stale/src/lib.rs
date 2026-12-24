//! Whether a `-dead_strip` patch keeps alive, visibly, what a fresh link strips.
//!
//! A patch only grows liveness: it seeds changed objects with their old
//! atoms and leaves other objects' atoms be. Dead bytes are harmless; an
//! export or a bind they keep is not (a fresh link would export less, or
//! not bind a symbol that may be missing at run time), so such patches are
//! declined.
use bald_macho_ids::InputSymbolId;
use bald_macho_incr_state::StateView;
use bald_macho_input::{MachoObject, MachoSection};
use bald_macho_names::{NameId, ObjectNames};
use bald_macho_types::SectionKind;
use rustc_hash::{FxHashMap, FxHashSet};

/// What the changed objects are, and what keeps a name alive without them.
pub struct Outside<'a> {
    pub state: &'a StateView<'a>,
    /// The recorded objects this patch replaces or removes.
    pub old: &'a [usize],
    pub old_set: &'a FxHashSet<u32>,
    /// Global `index` has a referrer outside the changed objects.
    pub used: &'a dyn Fn(usize) -> bool,
    /// The name roots the link: required, or exported by `-exported_symbol`
    /// patterns or a dylib's or bundle's globals. Its recorded global, if
    /// it has one, comes with it.
    pub rooted: &'a dyn Fn(&[u8], Option<usize>) -> bool,
    /// No image can see a strong definition of this name: an executable that
    /// exports none of Rust's mangled names keeps it without effect.
    pub unseen: &'a dyn Fn(&[u8]) -> bool,
    /// The recorded global a changed object's symbol names.
    pub resolved: &'a dyn Fn(usize, usize) -> Option<usize>,
}

/// What a fresh link would no longer export or bind.
pub enum Stale {
    /// A name only `live`, not `fresh`, keeps, or one the old changed
    /// objects referred to that nothing still does.
    Name(String),
    /// Unchanged objects that define names only the old changed objects
    /// referred to. The record leaves out an object's references to its
    /// own names, so it may still reach them: placed with the changed
    /// objects, their relocations tell. rust-analyzer's `ide_db` unit kept
    /// a `Debug::fmt` its own code calls, whose other caller moved units.
    Definers(Vec<usize>),
}

fn is_metadata(section: &MachoSection) -> bool {
    section.is_section(SectionKind::EhFrame) || section.is_section(SectionKind::CompactUnwind)
}

/// The atoms, by object and index, that a patch keeps though a fresh link
/// strips them.
pub fn unreached(objects: &[MachoObject<'_>], live: &[Vec<bool>], fresh: &[Vec<bool>]) -> FxHashSet<(usize, usize)> {
    let mut found = FxHashSet::default();
    for (oi, object) in objects.iter().enumerate() {
        for (ai, section) in object.sections.iter().enumerate() {
            if live[oi][ai] && !fresh[oi][ai] && !is_metadata(section) {
                found.insert((oi, ai));
            }
        }
    }
    found
}

/// The names that `atoms` refer to.
pub fn names_of(
    objects: &[MachoObject<'_>],
    atoms: &FxHashSet<(usize, usize)>,
    names: &ObjectNames,
) -> FxHashSet<NameId> {
    (atoms.iter())
        .flat_map(|&(oi, ai)| objects[oi].sections[ai].relocs.iter().map(move |reloc| (oi, reloc)))
        .filter(|(_, reloc)| reloc.is_extern())
        .map(|(oi, reloc)| names.get(InputSymbolId::from_indices_unchecked(oi, reloc.symbolnum() as usize)))
        .collect()
}

/// The first stale name, by byte order, or else the definers to place to
/// tell. `symbols_by_atom` is from `bald_macho_incr_live::atom_symbols`.
/// `lost` gets the recorded imports a fresh link would not bind any more:
/// the patch must take out each of them.
pub fn stale_name(
    objects: &[MachoObject<'_>],
    symbols_by_atom: &[Vec<Vec<usize>>],
    live: &[Vec<bool>],
    fresh: &[Vec<bool>],
    outside: &Outside<'_>,
    lost: &mut Vec<usize>,
) -> Option<Stale> {
    let Outside { state, old, old_set, used, rooted, unseen, resolved } = *outside;
    // Recorded names go by their index, which orders them by their bytes;
    // the others, few, by name.
    let mut referenced: FxHashSet<usize> = FxHashSet::default();
    let mut referenced_names: FxHashSet<&[u8]> = FxHashSet::default();
    let (mut candidates, mut candidate_names) = (Vec::new(), Vec::new());
    for (oi, object) in objects.iter().enumerate() {
        // Each symbol once, however many relocations name it.
        let mut seen = vec![false; object.symbols.len()];
        for (ai, section) in object.sections.iter().enumerate() {
            // Frames follow their functions; what they name stays referenced.
            let metadata = is_metadata(section);
            let stale = !metadata && live[oi][ai] && !fresh[oi][ai];
            if !(metadata || fresh[oi][ai] || stale) {
                continue;
            }
            if stale {
                for &si in &symbols_by_atom[oi][ai] {
                    let symbol = &object.symbols[si];
                    // A visible weak copy elsewhere exports a hidden one that won.
                    let hidden = symbol.is_private_ext()
                        && !(symbol.is_weak_def()
                            && resolved(oi, si).is_some_and(|global| state.weak_copy_counts(global).1 != 0));
                    let unseen = !symbol.is_weak_def() && unseen(object.sym_name(symbol));
                    if symbol.is_ext() && !hidden && symbol.is_defined_sect() && !unseen {
                        return Some(Stale::Name(String::from_utf8_lossy(object.sym_name(symbol)).into_owned()));
                    }
                }
            }
            for reloc in section.relocs.iter().filter(|reloc| reloc.is_extern()) {
                let at = reloc.symbolnum() as usize;
                // A local definition is judged by its own atom: no image
                // exports or binds it, nor is it a global of the same name.
                let Some(symbol) = object.symbols.get(at).filter(|symbol| symbol.is_ext()) else {
                    continue;
                };
                if !stale && std::mem::replace(&mut seen[at], true) {
                    continue;
                }
                match (resolved(oi, at), stale) {
                    (Some(global), true) => candidates.push(global),
                    (Some(global), false) => _ = referenced.insert(global),
                    (None, true) => candidate_names.push(object.sym_name(symbol)),
                    (None, false) => _ = referenced_names.insert(object.sym_name(symbol)),
                }
            }
        }
    }
    // Selector stubs call `_objc_msgSend` for the code that names them.
    let selector = |name: &[u8]| name.starts_with(b"_objc_msgSend$");
    if referenced_names.iter().any(|name| selector(name))
        || referenced.iter().any(|&global| selector(state.global_at(global).name.as_bytes()))
    {
        referenced_names.insert(b"_objc_msgSend");
        referenced.extend(state.global_index_bytes(b"_objc_msgSend"));
    }
    // Each import's users with a live reference among the changed objects' old selves.
    let mut old_import_users: FxHashMap<usize, u32> = FxHashMap::default();
    for &index in old {
        // References only dead-stripped atoms made kept nothing alive.
        candidates.extend(state.live_refs(index));
        // Nor does the record tell which of its weak copies that lost it
        // used: it used the winner in their place.
        candidates.extend(
            state.weak_copies(index).map(|(global, _)| global).filter(|&global| state.global_at(global).addr != 0),
        );
        for import in state.import_refs(index) {
            *old_import_users.entry(import).or_default() += 1;
            candidate_names.push(state.import_at(import).name.as_bytes());
        }
    }
    // An import's name can be a global's too, where the record holds both.
    candidate_names.sort_unstable();
    candidate_names.dedup();
    candidate_names.retain(|name| match state.global_index_bytes(name) {
        Some(global) => {
            candidates.push(global);
            false
        }
        None => true,
    });
    candidates.sort_unstable();
    candidates.dedup();
    // An absolute definition has no atom to judge it by.
    for (oi, object) in objects.iter().enumerate() {
        for (si, symbol) in object.symbols.iter().enumerate() {
            if symbol.is_stab() || !symbol.is_ext() || symbol.is_private_ext() || !symbol.is_absolute() {
                continue;
            }
            let (name, global) = (object.sym_name(symbol), resolved(oi, si));
            let kept = symbol.n_desc & bald_macho_types::N_NO_DEAD_STRIP != 0
                || referenced_names.contains(name)
                || global.is_some_and(|global| referenced.contains(&global) || used(global))
                || rooted(name, global);
            if !kept {
                return Some(Stale::Name(String::from_utf8_lossy(name).into_owned()));
            }
        }
    }
    let mut definers = Vec::new();
    // The first stale name of each kind, by byte order.
    let mut first: Option<&[u8]> = None;
    for index in candidates {
        let global = state.global_at(index);
        let name = global.name.as_bytes();
        if referenced.contains(&index) || referenced_names.contains(name) || used(index) || rooted(name, Some(index)) {
            continue;
        }
        match global.definer {
            // A changed object's own definition is judged by its atom, above.
            Some(definer) if old_set.contains(&definer.get()) => {}
            Some(definer) => definers.push(definer.index()),
            None => {
                first = Some(name);
                break;
            }
        }
    }
    for name in candidate_names {
        if first.is_some_and(|first| first <= name) {
            break;
        }
        if referenced_names.contains(name) || rooted(name, None) {
            continue;
        }
        let import = std::str::from_utf8(name).ok().and_then(|name| state.import_index(name));
        match import {
            Some(index) if state.import_users(index) > old_import_users.get(&index).copied().unwrap_or(0) => {}
            Some(index) if old_import_users.contains_key(&index) => lost.push(index),
            // One the image lacks would come in for code nothing reaches.
            _ => {
                first = Some(name);
                break;
            }
        }
    }
    if let Some(name) = first {
        return Some(Stale::Name(String::from_utf8_lossy(name).into_owned()));
    }
    definers.sort_unstable();
    definers.dedup();
    (!definers.is_empty()).then_some(Stale::Definers(definers))
}
