//! Which old section symbols a patch replaces: those its changed objects'
//! old atoms held. An address inside one is theirs; one at a boundary may
//! be a label after a changed atom's last byte (`_end:`), or an unchanged
//! neighbour's, which the address alone cannot tell apart.
use bald_macho_core::Def;
use bald_macho_ids::InputSymbolId;
use bald_macho_incr_image::image::OutputImage;
use bald_macho_incr_ranges::Ranges;
use bald_macho_incr_state::StateView;
use bald_macho_input::MachoObject;
use bald_macho_link_synthetics::common::Symbol as CommonSymbol;
use bald_macho_names::{NameId, NameTable, ObjectNames};
use bald_macho_types::{N_ABS, N_EXT, N_PEXT, N_SECT, N_TYPE, Nlist64};
use rustc_hash::{FxHashMap, FxHashSet};
use std::cell::OnceCell;

pub mod islands;
pub mod table;

/// Where an old symbol lies against the changed objects' old atoms.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Place {
    /// Inside a changed atom, or at a boundary of one no unchanged atom
    /// shares: a label after a changed atom's last byte is its own.
    Changed,
    /// At a changed atom's start, where an unchanged atom also ends.
    SharedStart,
    /// At a changed atom's end, where an unchanged atom also starts.
    SharedEnd,
    /// Elsewhere: an unchanged object's.
    Unchanged,
}

pub struct Freed<'a> {
    ranges: Ranges,
    state: &'a StateView<'a>,
    changed: &'a (dyn Fn(usize) -> bool + Sync),
    par: &'a bald_par::Par,
    /// The range boundaries an unchanged atom also has (sorted), found on
    /// the first symbol at a boundary: most patches meet none.
    shared: OnceCell<Vec<u64>>,
    /// Where the changed objects' old atoms start that other objects' copies
    /// may have been folded onto.
    folded_onto: FxHashSet<u64>,
    /// Those where an unchanged object's atom starts too, found on the
    /// first local label at one: most patches meet none.
    held_elsewhere: OnceCell<FxHashSet<u64>>,
    /// Where an atom ends in a local label, and whether a changed object's.
    end_labels: OnceCell<Vec<(u64, bool)>>,
}

impl<'a> Freed<'a> {
    /// `old_ranges` are the changed objects' old atoms; `changed` says
    /// which state objects are changed or removed.
    pub fn new(
        par: &'a bald_par::Par,
        old_ranges: &[(u64, u64)],
        state: &'a StateView<'a>,
        changed: &'a (dyn Fn(usize) -> bool + Sync),
    ) -> Result<Self, String> {
        let literal: Vec<bool> = (0..state.section_count())
            .map(|section| {
                use bald_macho_types::{S_4BYTE_LITERALS, S_8BYTE_LITERALS, S_16BYTE_LITERALS, S_CSTRING_LITERALS};
                let kind = state.section(section).flags & bald_macho_types::SECTION_TYPE;
                matches!(kind, S_CSTRING_LITERALS | S_4BYTE_LITERALS | S_8BYTE_LITERALS | S_16BYTE_LITERALS)
            })
            .collect();
        let mut folded_onto = FxHashSet::default();
        for atom in (0..state.object_count()).filter(|&object| changed(object)).flat_map(|object| state.atoms(object)) {
            // Nothing tells the address of an empty atom's label from another's.
            if atom.end_label && atom.slot.max(atom.size) == 0 {
                return Err("a changed object has a label in an empty section, or on a copy that was dropped".into());
            }
            if atom.shared || literal.get(atom.out_sec as usize) == Some(&true) {
                folded_onto.insert(atom.addr);
            }
        }
        Ok(Self {
            ranges: Ranges::new(old_ranges),
            state,
            changed,
            par,
            shared: OnceCell::new(),
            folded_onto,
            held_elsewhere: OnceCell::new(),
            end_labels: OnceCell::new(),
        })
    }

    /// Whether a label at the end of an atom of a changed (or an unchanged)
    /// object lies at `value`.
    fn ends_in_label(&self, value: u64, changed: bool) -> bool {
        use rayon::prelude::*;
        let labels = self.end_labels.get_or_init(|| {
            let mut labels: Vec<(u64, bool)> = (self.par.into_iter(0..self.state.object_count()))
                .flat_map_iter(|object| {
                    let changed = (self.changed)(object);
                    let atoms = self.state.atoms(object).filter(|atom| atom.end_label);
                    atoms.map(move |atom| (atom.addr.saturating_add(atom.size), changed))
                })
                .collect();
            labels.sort_unstable();
            labels
        });
        labels.binary_search(&(value, changed)).is_ok()
    }

    /// Whether a changed object's old atom at `value` has an unchanged
    /// object's copy folded onto it, or the same literal.
    fn held_elsewhere(&self, value: u64) -> bool {
        use rayon::prelude::*;
        let (state, changed, folded_onto) = (self.state, self.changed, &self.folded_onto);
        let held = self.held_elsewhere.get_or_init(|| {
            (self.par.into_iter(0..state.object_count()))
                .filter(|&object| !changed(object))
                .flat_map_iter(|object| state.atoms(object).map(|atom| atom.addr))
                .filter(|addr| folded_onto.contains(addr))
                .collect()
        });
        held.contains(&value)
    }

    pub fn ranges(&self) -> &Ranges {
        &self.ranges
    }

    pub fn place(&self, value: u64) -> Place {
        let inside = self.ranges.contains(value);
        let before = value != 0 && self.ranges.contains(value - 1);
        if inside == before {
            return if inside { Place::Changed } else { Place::Unchanged };
        }
        if self.shared.get_or_init(|| self.shared_boundaries()).binary_search(&value).is_err() {
            Place::Changed
        } else if inside {
            Place::SharedStart
        } else {
            Place::SharedEnd
        }
    }

    /// Whether old symbol `symbol`, named `name`, is a changed object's.
    pub fn stale<'n>(
        &self,
        symbol: &Nlist64,
        names: &ChangedNames<'_>,
        name: impl FnOnce() -> Result<&'n [u8], String>,
    ) -> Result<bool, String> {
        let global = symbol.n_type & (N_EXT | N_PEXT) != 0;
        let place = self.place(symbol.n_value);
        if symbol.n_type & N_TYPE == N_SECT && global && place != Place::Unchanged && self.at_boundary(symbol.n_value) {
            let name = name()?;
            // A boundary can also hold a common the linker allocated beside
            // a changed atom: it stays, whichever objects declare it.
            if names.kept_common(name, self.state) {
                return Ok(false);
            }
            return Ok(match place {
                // A label just past a changed atom's last byte is its own.
                Place::Changed => !self.defined_elsewhere(name, names),
                // Where an unchanged atom ends or starts, a global is that
                // atom's unless a changed object defined the name.
                Place::SharedStart | Place::SharedEnd | Place::Unchanged => names.defined.contains(name),
            });
        }
        // A local there names the end of one atom or the start of the next,
        // and the state records no local's name.
        if symbol.n_type & N_TYPE == N_SECT
            && !global
            && matches!(place, Place::SharedStart | Place::SharedEnd)
            && self.ends_in_label(symbol.n_value, place == Place::SharedEnd)
        {
            return Err("a local label ends an atom where another starts".into());
        }
        // Nor does it say which copy a label names: the one the image kept
        // or one folded onto it, which an unchanged object may hold.
        if symbol.n_type & N_TYPE == N_SECT
            && !global
            && matches!(place, Place::Changed | Place::SharedStart)
            && self.folded_onto.contains(&symbol.n_value)
            && self.held_elsewhere(symbol.n_value)
        {
            return Err("a local label names a copy two objects share".into());
        }
        // Each case reads the name at most once.
        let mut name = Some(name);
        let mut read =
            || name.take().map_or_else(|| Err(String::from("a symbol's name was read twice")), |name| name());
        Ok(match symbol.n_type & N_TYPE {
            N_SECT => match place {
                Place::Changed | Place::SharedStart => !(global && self.defined_elsewhere(read()?, names)),
                Place::SharedEnd => false,
                Place::Unchanged => global && !names.absolute.is_empty() && names.absolute.contains(read()?),
            },
            N_ABS if global && !names.absolute.is_empty() => names.absolute.contains(read()?),
            _ => false,
        })
    }

    /// Whether `name` is an unchanged object's and no changed one's: its
    /// bytes were folded into a changed atom's (coalesced literals, ICF),
    /// which keep their place, and a full link still names them so.
    fn defined_elsewhere(&self, name: &[u8], names: &ChangedNames<'_>) -> bool {
        !names.defined.contains(name)
            && std::str::from_utf8(name)
                .ok()
                .and_then(|name| self.state.global(name))
                .and_then(|global| global.definer)
                .is_some_and(|definer| !(self.changed)(definer.index()))
    }

    fn at_boundary(&self, value: u64) -> bool {
        self.ranges.contains(value) != (value != 0 && self.ranges.contains(value - 1))
    }

    /// Each boundary of the changed ranges an unchanged atom, or an
    /// unchanged object's thunk (left where a patch moved its function
    /// from), starts at, ends at or covers, and each where a selector stub starts.
    fn shared_boundaries(&self) -> Vec<u64> {
        use bald_macho_incr_state::GlobalState;
        use rayon::prelude::*;
        let bounds: Vec<u64> = self.ranges.bounds().flat_map(|(from, to)| [from, to]).collect();
        let cover = |shared: &mut Vec<u64>, start: u64, end: u64| {
            let first = bounds.partition_point(|&bound| bound < start);
            shared.extend(bounds[first..].iter().take_while(|&&bound| bound <= end));
        };
        let (state, changed) = (self.state, self.changed);
        let mut shared = (self.par.into_iter(0..state.object_count()))
            .filter(|&object| !changed(object))
            .fold(Vec::new, |mut shared, object| {
                for atom in state.atoms(object) {
                    cover(&mut shared, atom.addr, atom.addr.saturating_add(atom.slot.max(atom.size)));
                }
                for global in state.defines(object).map(|index| state.global_at(index)) {
                    if global.flags & GlobalState::THUNK != 0 {
                        cover(&mut shared, global.addr, global.addr);
                    }
                }
                shared
            })
            .reduce(Vec::new, |mut left, mut right| {
                left.append(&mut right);
                left
            });
        // A selector stub an earlier patch made may follow a changed atom.
        for selector in state.objc_slots() {
            cover(&mut shared, selector.stub, selector.stub);
        }
        shared.sort_unstable();
        shared.dedup();
        shared
    }
}

/// Whether the image names a local label at the end of atom `atom` of
/// `object`, among the atom's `symbols` (`bald_macho_incr_live::atom_symbols`).
pub fn has_end_label(object: &MachoObject<'_>, atom: usize, symbols: &[usize]) -> bool {
    let atom = &object.sections[atom];
    symbols.iter().map(|&index| &object.symbols[index]).any(|symbol| {
        symbol.n_value == atom.addr + atom.size
            && symbol.n_type & (N_EXT | N_PEXT) == 0
            && !bald_macho_core::is_temporary_name(object.sym_name(symbol))
    })
}

/// The names the changed objects defined, with their aliases.
pub struct ChangedNames<'a> {
    /// Absolute definitions and public thunks, which can lie outside their
    /// object's atoms: their old symbols go by name wherever they are.
    pub absolute: FxHashSet<&'a [u8]>,
    /// Every one, for a global at a changed atom's end where an unchanged
    /// one starts.
    pub defined: FxHashSet<&'a [u8]>,
    /// None of `defined` is a common: known without a lookup of each.
    plain: bool,
    /// Each `-alias`'s real name.
    aliases: FxHashMap<&'a str, &'a str>,
}

impl ChangedNames<'_> {
    /// Whether `name` is a common's, or an alias of one. A patch writes no
    /// common's symbol, and none changes: one whose object declares another
    /// is refused (`bald_macho_incr_refs::commons::check`).
    fn kept_common(&self, name: &[u8], state: &StateView<'_>) -> bool {
        use bald_macho_incr_state::GlobalState;
        if self.plain && self.defined.contains(name) {
            return false;
        }
        let Ok(mut name) = std::str::from_utf8(name) else { return false };
        // An alias may name another.
        for _ in 0..self.aliases.len() {
            let Some(&real) = self.aliases.get(name) else { break };
            name = real;
        }
        state.global(name).is_some_and(|global| global.flags & GlobalState::COMMON != 0)
    }
}

impl<'a> ChangedNames<'a> {
    pub fn new(state: &StateView<'a>, changed: &FxHashSet<usize>, aliases: &'a [(String, String)]) -> Self {
        use bald_macho_incr_state::GlobalState;
        let (mut absolute, mut defined) = (FxHashSet::default(), FxHashSet::default());
        let mut commons = false;
        for global in changed.iter().flat_map(|&object| state.defines(object)).map(|index| state.global_at(index)) {
            if global.flags & (GlobalState::ABSOLUTE | GlobalState::THUNK) != 0 {
                absolute.insert(global.name.as_bytes());
            }
            commons |= global.flags & GlobalState::COMMON != 0;
            defined.insert(global.name.as_bytes());
        }
        // An alias may name a common that no changed object defines.
        let plain = !commons && aliases.is_empty();
        bald_macho_aliases::expand_names(&mut absolute, aliases);
        bald_macho_aliases::expand_names(&mut defined, aliases);
        let aliases = aliases.iter().map(|(real, alias)| (alias.as_str(), real.as_str())).collect();
        Self { absolute, defined, plain, aliases }
    }
}

/// A common `N_GSYM` an old debug-map group held, by its object's path.
pub struct OwnedCommon {
    pub path: Vec<u8>,
    pub name: Vec<u8>,
}

/// The tentative definitions the changed objects declare, as a full link
/// lists them for their debug maps. `owned` holds each common `N_GSYM` the
/// changed objects' old debug-map groups had: a patch keeps every
/// common's declarations (see `bald_macho_incr_refs::commons::check`), so
/// the object that owned one, by the largest declaration, still does. The
/// rest are listed under no object, for their section alone. `paths`
/// holds the debug-map path each changed object had, and `groups` those
/// that had a group. An object that gains one may now own a common, which
/// only the full link's choice among every declaration tells.
pub fn changed_commons(
    objects: &[MachoObject<'_>],
    (names, object_names): (&NameTable<'_>, &ObjectNames),
    globals: &bald_macho_names::map::NameMap<Def>,
    (owned, groups): (&[OwnedCommon], &FxHashSet<&[u8]>),
    paths: &[Vec<u8>],
    image: &OutputImage,
) -> Result<Vec<CommonSymbol>, String> {
    let owners: FxHashMap<NameId, usize> = (owned.iter())
        .filter_map(|owned| Some((names.find(&owned.name)?, paths.iter().position(|object| *object == owned.path)?)))
        .collect();
    let section_of = |addr: u64| {
        (image.sections.iter())
            .find(|section| section.addr <= addr && addr < section.addr + section.size)
            .map(|section| section.number)
    };
    let mut commons: Vec<CommonSymbol> = Vec::new();
    for (index, object) in objects.iter().enumerate() {
        let mapped = object.symbols.iter().any(Nlist64::is_stab)
            || object.sections.iter().any(|section| section.in_segment(bald_macho_types::Segment::Dwarf));
        let gains_group = mapped && !groups.contains(paths[index].as_slice());
        for (symbol_index, _) in object.symbols.iter().enumerate().filter(|(_, symbol)| symbol.is_common()) {
            let name = object_names.get(InputSymbolId::from_indices_unchecked(index, symbol_index));
            let Some(&Def::Common { addr }) = globals.get(&name) else { continue };
            let Some(section) = section_of(addr) else { continue };
            if gains_group {
                return Err(format!("{} gains debug information for a common", object.name));
            }
            if commons.iter().all(|common| common.name != name) {
                let object = owners.get(&name).copied().unwrap_or(usize::MAX);
                commons.push(CommonSymbol { object, name, address: addr, section, private: false });
            }
        }
    }
    Ok(commons)
}
