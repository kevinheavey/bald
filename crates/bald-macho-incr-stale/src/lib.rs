//! Whether a `-dead_strip` patch keeps alive, visibly, what a fresh link strips.
//!
//! A patch only grows liveness: it seeds changed objects with their old
//! atoms and leaves other objects' atoms be. Dead bytes are harmless; an
//! export or a bind they keep is not (a fresh link would export less, or
//! not bind a symbol that may be missing at run time), so such patches are
//! declined.
use bald_macho_incr_state::StateView;
use bald_macho_input::MachoObject;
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
    /// patterns or a dylib's or bundle's globals.
    pub rooted: &'a dyn Fn(&[u8]) -> bool,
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

/// The first stale name, by byte order, or else the definers to place to
/// tell. `symbols_by_atom` is from `bald_macho_incr_live::atom_symbols`.
pub fn stale_name(
    objects: &[MachoObject<'_>],
    symbols_by_atom: &[Vec<Vec<usize>>],
    live: &[Vec<bool>],
    fresh: &[Vec<bool>],
    outside: &Outside<'_>,
) -> Option<Stale> {
    let Outside { state, old, old_set, used, rooted } = *outside;
    let mut referenced: FxHashSet<&[u8]> = FxHashSet::default();
    let mut candidates: Vec<Vec<u8>> = Vec::new();
    for (oi, object) in objects.iter().enumerate() {
        for (ai, section) in object.sections.iter().enumerate() {
            // Frames follow their functions; what they name stays referenced.
            let metadata = section.is_section(SectionKind::EhFrame) || section.is_section(SectionKind::CompactUnwind);
            let stale = !metadata && live[oi][ai] && !fresh[oi][ai];
            if !(metadata || fresh[oi][ai] || stale) {
                continue;
            }
            if stale {
                for &si in &symbols_by_atom[oi][ai] {
                    let symbol = &object.symbols[si];
                    if symbol.is_ext() && !symbol.is_private_ext() && symbol.is_defined_sect() {
                        return Some(Stale::Name(String::from_utf8_lossy(object.sym_name(symbol)).into_owned()));
                    }
                }
            }
            for reloc in section.relocs.iter().filter(|reloc| reloc.is_extern()) {
                let Some(symbol) = object.symbols.get(reloc.symbolnum() as usize) else {
                    continue;
                };
                let name = object.sym_name(symbol);
                if stale {
                    candidates.push(name.to_vec());
                } else {
                    referenced.insert(name);
                }
            }
        }
    }
    // Selector stubs call `_objc_msgSend` for the code that names them.
    if referenced.iter().any(|name| name.starts_with(b"_objc_msgSend$")) {
        referenced.insert(b"_objc_msgSend");
    }
    // Each import's users with a live reference among the changed objects' old selves.
    let mut old_import_users: FxHashMap<usize, u32> = FxHashMap::default();
    for &index in old {
        // References only dead-stripped atoms made kept nothing alive.
        candidates.extend(state.live_refs(index).map(|global| state.global_at(global).name.as_bytes().to_vec()));
        for import in state.import_refs(index) {
            *old_import_users.entry(import).or_default() += 1;
            candidates.push(state.import_at(import).name.as_bytes().to_vec());
        }
    }
    candidates.sort_unstable();
    candidates.dedup();
    let mut definers = Vec::new();
    for name in candidates {
        if referenced.contains(name.as_slice()) || rooted(&name) {
            continue;
        }
        let stale = if let Some(index) = state.global_index_bytes(&name) {
            match state.global_at(index).definer {
                _ if used(index) => false,
                // A changed object's own definition is judged by its atom, above.
                Some(definer) if old_set.contains(&definer.get()) => false,
                Some(definer) => {
                    definers.push(definer.index());
                    false
                }
                None => true,
            }
        } else if let Some(index) = std::str::from_utf8(&name).ok().and_then(|name| state.import_index(name)) {
            state.import_users(index) <= old_import_users.get(&index).copied().unwrap_or(0)
        } else {
            false
        };
        if stale {
            return Some(Stale::Name(String::from_utf8_lossy(&name).into_owned()));
        }
    }
    definers.sort_unstable();
    definers.dedup();
    (!definers.is_empty()).then_some(Stale::Definers(definers))
}
