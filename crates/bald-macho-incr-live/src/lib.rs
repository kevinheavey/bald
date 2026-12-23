use bald_symbol_pattern::bytes::BytePattern;
pub mod match_atoms;
pub mod placement;
/// Weak definitions in a patch, resolved as the full link resolved them:
/// the first strong copy, else the first weak one, in link order. A copy
/// that loses is not placed, and references reach the winner. A weak name
/// stays visible unless every copy, winning or not, is hidden.
pub mod weak;

use bald_macho_core::Def;
use bald_macho_ids::AtomId;
use bald_macho_incr_state::{StateView, key};
use bald_macho_input::MachoObject;
use bald_macho_names::{NameId, NameTable, ObjectNames};
use rustc_hash::{FxHashMap, FxHashSet};

/// The symbols, by index, that each object's live atoms refer to through
/// an external relocation.
pub fn live_references(objects: &[MachoObject<'static>], live: &[Vec<bool>]) -> Vec<FxHashSet<u32>> {
    (objects.iter().zip(live))
        .map(|(object, live)| {
            (object.sections.iter().zip(live))
                .filter(|(_, live)| **live)
                .flat_map(|(section, _)| section.relocs.iter())
                .filter(|reloc| reloc.is_extern())
                .map(|reloc| reloc.symbolnum())
                .collect()
        })
        .collect()
}

/// Each atom's defined symbols, by index, in symbol-table order.
pub fn atom_symbols(object: &MachoObject) -> Vec<Vec<usize>> {
    let mut by_atom = vec![Vec::new(); object.sections.len()];
    for (index, symbol) in object.symbols.iter().enumerate() {
        if !symbol.is_stab()
            && symbol.is_defined_sect()
            && let Some(list) = by_atom.get_mut(object.sym_sect[index].index())
        {
            list.push(index);
        }
    }
    by_atom
}

/// An atom's key: the first of its `symbols` naming its start, else its
/// section and contents, else (zerofill, or a section no link places) its
/// rank among that section's atoms.
pub fn atom_key(object: &MachoObject, atom: usize, rank: usize, symbols: &[usize]) -> u64 {
    let section = &object.sections[atom];
    // A link never places these (DWARF is most of an object with debug
    // information), so no old atom can match them: skip hashing their bytes.
    if match_atoms::skipped(section) {
        return key(format!("#{},{}#{rank}", section.segname, section.sectname).as_bytes());
    }
    // The assembler's temporary labels (`ltmp3`, `Lfunc_end2`) are
    // renumbered by any edit before them, so they name nothing.
    let named = (symbols.iter()).map(|&index| &object.symbols[index]).find(|symbol| {
        symbol.n_value == section.addr
            && !object.sym_name(symbol).starts_with(b"l")
            && !object.sym_name(symbol).starts_with(b"L")
    });
    if let Some(symbol) = named {
        return key(object.sym_name(symbol));
    }
    // Else its contents, which an edit elsewhere leaves alone, as it does
    // not the atom's rank; identical atoms may share one old slot or another.
    let bytes = object.section_bytes(section);
    if bytes.is_empty() || bald_macho_core::section_policy(&section.segname, &section.sectname, section.flags).exact() {
        return key(format!("#{},{}#{rank}", section.segname, section.sectname).as_bytes());
    }
    let prefix = format!("#{},{}#", section.segname, section.sectname);
    let mut contents = Vec::with_capacity(prefix.len() + bytes.len());
    contents.extend_from_slice(prefix.as_bytes());
    contents.extend_from_slice(bytes);
    key(&contents)
}

/// Every atom's key, with `symbols_by_atom` from [`atom_symbols`].
pub fn atom_keys(object: &MachoObject, symbols_by_atom: &[Vec<usize>]) -> Vec<u64> {
    let mut ranks: FxHashMap<(&str, &str), usize> = FxHashMap::default();
    (object.sections.iter().enumerate())
        .map(|(atom_index, atom)| {
            let rank = ranks.entry((atom.segname.as_str(), atom.sectname.as_str())).or_default();
            *rank += 1;
            atom_key(object, atom_index, *rank - 1, &symbols_by_atom[atom_index])
        })
        .collect()
}

/// Current Mach-O reachability, seeded with the image's retained atoms.
#[expect(clippy::too_many_arguments)]
pub fn live_atoms(
    par: &bald_par::Par,
    objects: &[MachoObject<'static>],
    globals: &FxHashMap<NameId, Def>,
    names: &NameTable,
    object_names: &ObjectNames,
    symbols_by_atom: &[Vec<Vec<usize>>],
    keys: &[Vec<u64>],
    dropped: &FxHashSet<(usize, usize)>,
    holds: &(dyn Fn(NameId) -> bool + Sync),
    state: &StateView<'_>,
    old: &crate::ObjectMap,
    dead_strip: bool,
    keep_all_globals: bool,
    (exported, unexported): (Option<&[BytePattern]>, Option<&[BytePattern]>),
    (weak, hidden): (&FxHashSet<NameId>, &FxHashSet<NameId>),
) -> Vec<Vec<bool>> {
    if !dead_strip {
        return objects
            .iter()
            .enumerate()
            .map(|(oi, object)| (0..object.sections.len()).map(|ai| !dropped.contains(&(oi, ai))).collect())
            .collect();
    }
    let exported = exported.map(bald_symbol_pattern::bytes::PatternSet::new);
    let unexported = unexported.map(bald_symbol_pattern::bytes::PatternSet::new);
    let mut selected = vec![None; names.len()];
    for (&name, &definition) in globals {
        if let Def::Section { obj, sect, .. } = definition {
            selected[name.index()] = Some((AtomId::new(obj, sect), weak.contains(&name)));
        }
    }
    use rayon::prelude::*;
    let retained: Vec<Vec<AtomId>> = par
        .iter(objects)
        .enumerate()
        .map(|(oi, object)| {
            let mut roots = Vec::new();
            let old_keys: FxHashSet<u64> =
                old.recorded_owner(oi).map(|id| state.atoms(id).map(|atom| atom.key).collect()).unwrap_or_default();
            for ai in 0..object.sections.len() {
                let held = symbols_by_atom[oi][ai].iter().any(|&si| {
                    let symbol = &object.symbols[si];
                    let name = object_names.get(bald_macho_ids::InputSymbolId::from_indices_unchecked(oi, si));
                    // Only a list exports an auto-hidden definition.
                    symbol.is_ext()
                        && (holds(name)
                            || (!symbol.is_private_ext()
                                && (exported.is_some() || unexported.is_some() || !hidden.contains(&name))
                                && (keep_all_globals || exported.is_some())
                                && exported.as_ref().is_none_or(|p| p.matches(object.sym_name(symbol)))
                                && unexported.as_ref().is_none_or(|p| !p.matches(object.sym_name(symbol)))))
                });
                if (held || old_keys.contains(&keys[oi][ai])) && !dropped.contains(&(oi, ai)) {
                    roots.push(AtomId::from_indices_unchecked(oi, ai));
                }
            }
            roots
        })
        .collect();
    let live = bald_macho_live::compute_selected(
        par,
        objects,
        names,
        object_names,
        selected,
        retained.into_iter().flatten().collect(),
        keep_all_globals && exported.is_none() && unexported.is_none(),
        |name| {
            matches!(globals.get(&name), Some(Def::Common { addr }) if *addr != 0)
                && std::str::from_utf8(names.get(name)).ok().and_then(|name| state.global(name)).is_some_and(|g| {
                    g.definer.is_some()
                        && g.flags
                            & (bald_macho_incr_state::GlobalState::ABSOLUTE
                                | bald_macho_incr_state::GlobalState::COMMON)
                            == 0
                })
        },
    );
    objects
        .iter()
        .enumerate()
        .map(|(oi, object)| {
            (0..object.sections.len()).map(|ai| live.sections[oi][ai] && !dropped.contains(&(oi, ai))).collect()
        })
        .collect()
}

/// Indexed by mini-link object. New owners follow the snapshot in the next state.
pub struct ObjectMap {
    owners: Vec<usize>,
    prior: usize,
}
impl ObjectMap {
    pub fn new(owners: Vec<usize>, state: &bald_macho_incr_state::StateView<'_>) -> Self {
        Self { owners, prior: state.object_count() }
    }
    /// The same objects with no recorded selves: nothing seeds their liveness.
    pub fn unrecorded(&self) -> Self {
        Self { owners: self.owners.clone(), prior: 0 }
    }
    pub fn owners(&self) -> &[usize] {
        &self.owners
    }
    pub fn recorded_owner(&self, mini: usize) -> Option<usize> {
        let owner = self.owner(mini);
        (owner < self.prior).then_some(owner)
    }

    pub fn owner(&self, mini: usize) -> usize {
        self.owners[mini]
    }
    pub fn previous(&self) -> impl Iterator<Item = Option<usize>> + '_ {
        self.owners.iter().map(|&i| (i < self.prior).then_some(i))
    }
    pub fn recorded(&self) -> impl Iterator<Item = &usize> {
        self.owners.iter().filter(|&&i| i < self.prior)
    }
    pub fn contains(&self, old: &usize) -> bool {
        *old < self.prior && self.owners.contains(old)
    }
}
#[test]
fn new_owners_have_no_previous_snapshot() {
    let map = ObjectMap { owners: vec![1, 3, 4, 0], prior: 3 };
    assert_eq!(map.previous().collect::<Vec<_>>(), [Some(1), None, None, Some(0)]);
    assert_eq!(map.recorded().copied().collect::<Vec<_>>(), [1, 0]);
    assert_eq!(map.owner(2), 4);
}
