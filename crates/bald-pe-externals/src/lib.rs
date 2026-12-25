#![forbid(unsafe_code)]

//! What a link's external symbols define and refer to, gathered once.
//!
//! Planning asks the same few things of every external symbol again and
//! again: which name each live definition has, which definition of a name
//! comes first, and what is referenced but not defined. Four in five of a
//! large C++ link's external symbols are copies of inline functions that
//! COMDAT selection dropped, or repeat another object's reference; each pass
//! over all of them reads half a gigabyte of Chromium's. Here one pass finds
//! the rest, and answers by name ID.

pub mod referred;

use bald_coff::{CoffObject, Names};
use bald_coff_index::External;
use bald_pe_archive_names::ArchiveNames;
use bald_pe_comdat::Comdat;
use bald_pe_placements::Placements;
use rayon::iter::{IndexedParallelIterator as _, ParallelIterator as _};
use std::borrow::Cow;
use std::sync::atomic::{AtomicU64, Ordering::Relaxed};

/// An external symbol defined in a section that the image keeps.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Live {
    /// Its index in the object's symbol table.
    pub symbol: u32,
    /// Its name's ID ([`Externals::id`]).
    pub id: u32,
    /// The section it is in, by index.
    pub section: u32,
    pub value: u32,
    pub sym_type: u16,
    /// Its section is a copy that gave up the name to another: the symbol
    /// defines nothing.
    pub replaced: bool,
}

/// Another external symbol and its name's ID.
pub type Other = (u32, u32);

/// One object's external symbols that are no plain references, in order.
#[derive(Clone, Debug, Default)]
pub struct Object {
    pub live: Vec<Live>,
    /// Those in sections that /OPT:REF collected.
    pub collected: Vec<Other>,
    /// Those in no section of the object: absolute and COMMON ones.
    pub others: Vec<Other>,
}

/// Where a symbol is: its object, above its index.
type Place = u64;
const NOWHERE: Place = u64::MAX;
const NO_ID: u32 = u32::MAX;

fn place(object: usize, symbol: u32) -> Place {
    (object as u64) << 32 | u64::from(symbol)
}

fn at(place: Place) -> Option<(usize, usize)> {
    (place != NOWHERE).then_some(((place >> 32) as usize, place as u32 as usize))
}

#[derive(Default)]
pub struct Externals<'a> {
    /// The link's name table, and the names it lacks, whose IDs come after
    /// its own.
    names: Names<'a>,
    known: usize,
    extra: ArchiveNames<'a>,
    pub objects: Vec<Object>,
    /// What live sections refer to, if that is known of all of them.
    pub referred: Option<referred::Referred>,
    /// By name ID, the first live definition, and the first reference.
    first: Vec<Place>,
    referenced: Vec<Place>,
    /// The IDs of the names with more than one live definition, ascending.
    repeated: Vec<u32>,
}

/// What a scan finds of an object, some of it without a name ID.
#[derive(Default)]
struct Scanned {
    object: Object,
    /// Its symbols whose names the link's table lacks, with what they are.
    unnumbered: Vec<(u32, Kind)>,
}

/// What a symbol is, with its position among those of an object.
#[derive(Clone, Copy)]
enum Kind {
    Reference,
    Live(usize),
    Collected(usize),
    Other(usize),
}

/// Note `place` in `slot` if it comes before what is there.
fn note(slot: &AtomicU64, place: Place) {
    // Most come later: do not take the line for those.
    if slot.load(Relaxed) > place {
        slot.fetch_min(place, Relaxed);
    }
}

fn nowhere(par: &bald_par::Par, count: usize) -> Vec<AtomicU64> {
    par.into_iter(0..count).with_min_len(1 << 14).map(|_| AtomicU64::new(NOWHERE)).collect()
}

fn settled(par: &bald_par::Par, places: Vec<AtomicU64>) -> Vec<Place> {
    par.into_iter(places).with_min_len(1 << 14).map(AtomicU64::into_inner).collect()
}

impl<'a> Externals<'a> {
    pub fn new(
        par: &bald_par::Par,
        objects: &'a [CoffObject<'a>],
        placements: &[Placements],
        comdats: &[Vec<Option<Comdat>>],
        names: Names<'a>,
    ) -> Self {
        let known = names.map_or(0, |names| names.count());
        let referenced = nowhere(par, known);
        let scan = |(oi, object): (usize, &CoffObject<'a>)| -> Scanned {
            let mut found = Scanned::default();
            let placements = &placements[oi];
            // Only a section that gave up its name needs its role.
            let role = |section: usize| comdats[oi][section];
            let ids = names.and_then(|names| object.name_ids(names.table()));
            for external in object.externals() {
                let name = || object.symbol_name_of(external.index);
                let id = || {
                    let recorded = ids.map(|ids| ids[external.index as usize]).filter(|&id| id != NO_ID);
                    let looked = || names.and_then(|names| names.lookup(name())).map(|id| id as u32);
                    recorded.or_else(looked).unwrap_or(NO_ID)
                };
                let Object { live, collected, others } = &mut found.object;
                let (id, kind) = if external.is_reference() {
                    let id = id();
                    if let Some(slot) = referenced.get(id as usize) {
                        note(slot, place(oi, external.index));
                    }
                    (id, Kind::Reference)
                } else if let Some(section) = external.section() {
                    let placement = placements[section];
                    if placement.dropped() && !placement.collected() {
                        continue;
                    }
                    let replaced = placement.local_only
                        && role(section).is_some_and(|role| role.replaces(object, external.index as usize));
                    let id = id();
                    if !placement.dropped() {
                        let External { index: symbol, value, sym_type, .. } = *external;
                        live.push(Live { symbol, id, section: section as u32, value, sym_type, replaced });
                        (id, Kind::Live(live.len() - 1))
                    } else if replaced {
                        continue;
                    } else {
                        collected.push((external.index, id));
                        (id, Kind::Collected(collected.len() - 1))
                    }
                } else {
                    let id = id();
                    others.push((external.index, id));
                    (id, Kind::Other(others.len() - 1))
                };
                if id == NO_ID {
                    found.unnumbered.push((external.index, kind));
                }
            }
            found
        };
        let mut scanned: Vec<Scanned> = par.iter(objects).enumerate().map(scan).collect();
        let mut referenced = settled(par, referenced);
        let extra = number(par, objects, &mut scanned, &mut referenced, known);
        let first = nowhere(par, referenced.len());
        let live = |oi: usize| {
            let named = scanned[oi].object.live.iter().filter(|live| !live.replaced);
            named.map(move |live| (live.id, place(oi, live.symbol)))
        };
        let every = || par.into_iter(0..scanned.len());
        every().for_each(|oi| live(oi).for_each(|(id, place)| note(&first[id as usize], place)));
        let later = |&(id, place): &(u32, Place)| first[id as usize].load(Relaxed) != place;
        let mut repeated: Vec<u32> = every().flat_map_iter(|oi| live(oi).filter(later).map(|(id, _)| id)).collect();
        repeated.sort_unstable();
        repeated.dedup();
        let first = settled(par, first);
        let objects = par.into_iter(scanned).map(|scanned| scanned.object).collect();
        Self { names, known, extra, objects, referred: None, first, referenced, repeated }
    }

    /// `name`'s ID, if a symbol or the link's table has it.
    pub fn id(&self, name: &[u8]) -> Option<u32> {
        let known = self.names.and_then(|names| names.lookup(name));
        known.or_else(|| Some(self.known + self.extra.lookup(name)?)).map(|id| id as u32)
    }

    /// The IDs of `object`'s symbols' names, if the link's table gave it any;
    /// `u32::MAX` for those it lacks.
    pub fn table_ids<'o>(&self, object: &'o CoffObject<'_>) -> Option<&'o [u32]> {
        self.names.and_then(|names| object.name_ids(names.table()))
    }

    /// The ID in the link's table of the name with ID `id` here.
    pub fn table_id(&self, id: u32) -> Option<usize> {
        Some(id as usize).filter(|&id| id < self.known)
    }

    /// One more than the largest ID.
    pub fn count(&self) -> usize {
        self.first.len()
    }

    /// The object and symbol of a name's first live definition.
    pub fn first(&self, id: u32) -> Option<(usize, usize)> {
        at(*self.first.get(id as usize)?)
    }

    /// The object and symbol of the first plain reference to a name.
    pub fn referenced(&self, id: u32) -> Option<(usize, usize)> {
        at(*self.referenced.get(id as usize)?)
    }

    /// Whether `live`, of the object at `oi`, is its name's first definition.
    pub fn is_first(&self, oi: usize, live: &Live) -> bool {
        !live.replaced && self.first[live.id as usize] == place(oi, live.symbol)
    }

    /// The names with more than one live definition, by their IDs, ascending.
    pub fn repeated(&self) -> &[u32] {
        &self.repeated
    }

    /// Each name with a reference and no live definition, by its ID, with
    /// the object and symbol of the first one, in the order of those.
    pub fn undefined(&self, par: &bald_par::Par) -> Vec<(u32, usize, usize)> {
        let mut undefined: Vec<(Place, u32)> = (par.iter(&self.referenced).zip(&self.first).enumerate())
            .with_min_len(1 << 14)
            .filter(|&(_, (&referenced, &first))| referenced != NOWHERE && first == NOWHERE)
            .map(|(id, (&referenced, _))| (referenced, id as u32))
            .collect();
        par.sort_unstable(&mut undefined);
        undefined.into_iter().filter_map(|(place, id)| at(place).map(|(oi, symbol)| (id, oi, symbol))).collect()
    }
}

/// Give the names that the link's table lacks IDs from `known` on.
fn number<'a>(
    par: &bald_par::Par,
    objects: &'a [CoffObject<'a>],
    scanned: &mut [Scanned],
    referenced: &mut Vec<Place>,
    known: usize,
) -> ArchiveNames<'a> {
    let mut extra = ArchiveNames::default();
    let symbols: Vec<(usize, u32)> = (scanned.iter().enumerate())
        .flat_map(|(oi, scanned)| scanned.unnumbered.iter().map(move |&(symbol, _)| (oi, symbol)))
        .collect();
    if symbols.is_empty() {
        return extra;
    }
    let names = par.iter(&symbols).map(|&(oi, symbol)| Cow::Borrowed(objects[oi].symbol_name_of(symbol))).collect();
    let mut ids = extra.intern_all(par, names).into_iter().map(|id| known + id);
    referenced.resize(known + extra.symbol_count(), NOWHERE);
    for (oi, Scanned { object, unnumbered }) in scanned.iter_mut().enumerate() {
        for (&(symbol, kind), id) in unnumbered.iter().zip(&mut ids) {
            match kind {
                Kind::Reference => referenced[id] = referenced[id].min(place(oi, symbol)),
                Kind::Live(at) => object.live[at].id = id as u32,
                Kind::Collected(at) => object.collected[at].1 = id as u32,
                Kind::Other(at) => object.others[at].1 = id as u32,
            }
        }
    }
    extra
}

#[cfg(test)]
mod tests {
    use super::*;
    use bald_coff::SymbolNames;
    use bald_coff_types::{IMAGE_SYM_ABSOLUTE, IMAGE_SYM_CLASS_EXTERNAL};
    use bald_pe_write_plan::{Disposition, Placement};

    /// The external symbols `(name, section, value)` in an object of `sections` empty sections.
    fn object(sections: usize, symbols: &[(&str, i16, u32)]) -> Vec<u8> {
        let mut bytes = vec![0; 20 + 40 * sections];
        bytes[..2].copy_from_slice(&0x8664u16.to_le_bytes());
        bytes[2..4].copy_from_slice(&(sections as u16).to_le_bytes());
        let table = bytes.len() as u32;
        bytes[8..12].copy_from_slice(&table.to_le_bytes());
        bytes[12..16].copy_from_slice(&(symbols.len() as u32).to_le_bytes());
        for &(name, section, value) in symbols {
            let mut record = [0; 18];
            record[..name.len()].copy_from_slice(name.as_bytes());
            record[8..12].copy_from_slice(&value.to_le_bytes());
            record[12..14].copy_from_slice(&section.to_le_bytes());
            record[16] = IMAGE_SYM_CLASS_EXTERNAL;
            bytes.extend_from_slice(&record);
        }
        bytes.extend_from_slice(&4u32.to_le_bytes());
        bytes
    }

    #[test]
    fn names_are_found_with_and_without_ids_of_their_own() {
        let data = [
            object(3, &[("ref", 0, 0), ("one", 1, 4), ("lost", 2, 0), ("gone", 3, 0), ("common", 0, 8)]),
            object(1, &[("gone", 0, 0), ("one", 1, 8), ("ref", 0, 0), ("abs", -1, 5)]),
        ];
        let objects: Vec<_> = data.iter().map(|data| CoffObject::parse("x.obj", data).unwrap()).collect();
        let with = |disposition| Placement { disposition, ..Placement::default() };
        let (kept, lost, gone) = (Disposition::Retained, Disposition::Discarded, Disposition::Collected);
        let placements: Vec<Placements> =
            vec![vec![with(kept), with(lost), with(gone)].into(), vec![with(kept)].into()];
        let comdats = [vec![None; 3], vec![None]];
        let mut table = ArchiveNames::default();
        for name in [&b"unused"[..], b"one", b"gone"] {
            table.intern(name);
        }
        for names in [None, Some(&table as &dyn SymbolNames)] {
            bald_test_support_par::par(|par| {
                let externals = Externals::new(par, &objects, &placements, &comdats, names);
                let id = |name: &str| externals.id(name.as_bytes());
                let of = |name| id(name).unwrap();
                assert_eq!(externals.first(of("one")), Some((0, 1)));
                assert_eq!(externals.repeated(), [of("one")]);
                assert_eq!(externals.objects[1].live[0].id, of("one"));
                assert!(externals.is_first(0, &externals.objects[0].live[0]));
                assert!(!externals.is_first(1, &externals.objects[1].live[0]));
                assert_eq!(externals.objects[0].collected, [(3, of("gone"))]);
                assert_eq!(externals.objects[0].others, [(4, of("common"))]);
                assert_eq!(externals.objects[1].others, [(3, of("abs"))]);
                assert_eq!(objects[1].symbols.at(3).section_number, IMAGE_SYM_ABSOLUTE);
                assert_eq!(externals.undefined(par), [(of("ref"), 0, 0), (of("gone"), 1, 0)]);
                assert_eq!((id("lost"), id("absent")), (None, None));
                assert_eq!(externals.table_id(of("ref")), None);
                assert_eq!(id("unused").and_then(|id| externals.first(id)), None);
            });
        }
    }
}
