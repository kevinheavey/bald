#![forbid(unsafe_code)]

//! Counts ordinary CFG targets without collecting every symbol in the link.

use bald_coff::CoffObject;
use bald_coff_types::{
    IMAGE_SCN_MEM_EXECUTE, IMAGE_SYM_CLASS_EXTERNAL, IMAGE_SYM_CLASS_SECTION, IMAGE_SYM_CLASS_WEAK_EXTERNAL, SymbolId,
};
use bald_pe_image_layout::symbols::ImportAddresses;
use bald_pe_write_prepare::Prepared;
use rayon::iter::{IndexedParallelIterator as _, ParallelIterator as _};
use rustc_hash::{FxHashMap, FxHashSet};
use std::sync::atomic::{AtomicU64, Ordering::Relaxed};

/// What a guard table lists: an input's symbol, and whether the input lists it
/// itself; a name; or an object's delay-load thunk.
#[derive(Clone)]
pub enum Target {
    Input(usize, SymbolId, bool),
    Named(Vec<u8>),
    Delay(usize, u64),
}

#[derive(Clone, Copy)]
struct Native {
    rva: u64,
    executable: bool,
    function: bool,
}

fn native(objects: &[CoffObject<'_>], prepared: &Prepared<'_>, oi: usize, id: SymbolId) -> Option<Native> {
    let object = objects.get(oi)?;
    let symbol = object.symbols.get(id.index())?;
    let section = usize::try_from(symbol.section_number.checked_sub(1)?).ok()?;
    let placement = prepared.placements.get(oi)?.get(section)?;
    if placement.dropped()
        || placement.local_only
            && symbol.storage_class == IMAGE_SYM_CLASS_EXTERNAL
            && prepared.comdats[oi][section].is_some_and(|role| role.replaces_name(object.symbol_name(symbol)))
    {
        return None;
    }
    let out = &prepared.outsecs[placement.out.index()];
    if out.size == 0 {
        return None;
    }
    let value = if symbol.storage_class == IMAGE_SYM_CLASS_SECTION { 0 } else { u64::from(symbol.value) };
    Some(Native {
        rva: out.rva + placement.off + value,
        executable: out.chars & IMAGE_SCN_MEM_EXECUTE != 0,
        function: symbol.sym_type & 0x30 == 0x20,
    })
}

/// The lists the resolver defines (each also with i386's extra underscore).
const SYNTHETIC: [&[u8]; 4] =
    [b"__RUNTIME_PSEUDO_RELOC_LIST__", b"__RUNTIME_PSEUDO_RELOC_LIST_END__", b"__CTOR_LIST__", b"__DTOR_LIST__"];

/// A name to look up, and its ID in the link's name table: `NO_ID` if it has
/// none there.
type Name<'a> = (u32, &'a [u8]);
/// How many entries one job takes.
const CHUNK: usize = 1024;
const NO_ID: u32 = u32::MAX;

/// Where a wanted name is defined: an object above a symbol, or one of these
/// if there is no such definition.
type Place = u64;
const UNWANTED: Place = u64::MAX;
const WANTED: Place = u64::MAX - 1;

/// The wanted names' live definitions: an atomic for each of the link's
/// names, found without hashing or comparing one, and a map of the few
/// others.
struct Wanted<'a, 'n> {
    names: bald_coff::Names<'n>,
    by_id: Vec<AtomicU64>,
    others: FxHashMap<&'a [u8], AtomicU64>,
}

impl<'a, 'n> Wanted<'a, 'n> {
    fn new(par: &bald_par::Par, names: bald_coff::Names<'n>) -> Self {
        let count = names.map_or(0, |names| names.count());
        let by_id = par.into_iter(0..count).with_min_len(1 << 14).map(|_| AtomicU64::new(UNWANTED)).collect();
        Self { names, by_id, others: FxHashMap::default() }
    }

    fn ids<'o>(&self, object: &'o CoffObject<'_>) -> Option<&'o [u32]> {
        self.names.and_then(|names| object.name_ids(names.table()))
    }

    /// `name` with its ID, `known` if the object it is from has that.
    fn name(&self, known: Option<u32>, name: &'a [u8]) -> Name<'a> {
        let known = known.filter(|&id| id != NO_ID);
        let found = || self.names.and_then(|names| names.lookup(name)).map(|id| id as u32);
        (known.or_else(found).filter(|&id| (id as usize) < self.by_id.len()).unwrap_or(NO_ID), name)
    }

    fn symbol(&self, object: &'a CoffObject<'_>, index: usize) -> Name<'a> {
        self.name(self.ids(object).map(|ids| ids[index]), object.symbol_name(&object.symbols[index]))
    }

    /// Where `name`'s definition is kept, if it can be wanted.
    fn slot(&self, (id, name): Name<'_>) -> Option<&AtomicU64> {
        self.by_id.get(id as usize).or_else(|| self.others.get(name))
    }

    fn wanted(&self, name: Name<'_>) -> bool {
        self.slot(name).is_some_and(|slot| slot.load(Relaxed) != UNWANTED)
    }

    /// Want `name`; one without an ID needs a place first (`want_others`).
    fn want(&self, name: Name<'_>) -> bool {
        // Most are repeats: do not take the line for those.
        let slot = self.slot(name).filter(|slot| slot.load(Relaxed) == UNWANTED);
        slot.is_some_and(|slot| slot.swap(WANTED, Relaxed) == UNWANTED)
    }

    /// The definition of `name`, if it is wanted and has one.
    fn definition(&self, name: Name<'_>) -> Option<(usize, SymbolId)> {
        let place = self.slot(name)?.load(Relaxed);
        (place < WANTED).then(|| ((place >> 32) as usize, SymbolId::from_u32(place as u32)))
    }
}

/// Aliases, absolute or common definitions and ambiguous names retain the
/// full resolver. An input whose own symbol has no address (an undefined or
/// weak reference, or a copy in a dropped COMDAT) is looked up by name, as
/// the full resolver does: its one live native definition, else an import.
pub fn direct<'a, 'p: 'a>(
    par: &bald_par::Par,
    (objects, names): (&'a [CoffObject<'_>], bald_coff::Names<'_>),
    prepared: &Prepared<'p>,
    tables: [&'a [Target]; 5],
    imports: &ImportAddresses,
) -> Option<Vec<usize>> {
    let mut wanted = Wanted::new(par, names);
    // Want every entry's name, in parallel; returns those without an ID.
    let others: Vec<Option<Vec<&'a [u8]>>> = (par.iter(&tables))
        .flat_map(|table| table.chunks(CHUNK).collect::<Vec<_>>())
        .map(|entries| {
            let mut others = Vec::new();
            for entry in entries {
                let name = match entry {
                    Target::Named(name) => wanted.name(None, name.as_slice()),
                    Target::Input(oi, id, _) if native(objects, prepared, *oi, *id).is_none() => {
                        let object = objects.get(*oi)?;
                        let symbol = object.symbols.get(id.index())?;
                        // The resolver gives these no local address, so it looks them
                        // up by name: no section (an undefined or weak external), or a
                        // dropped or displaced COMDAT copy. A symbol of an empty
                        // output section keeps the full resolver.
                        if symbol.section_number <= 0
                            && symbol.storage_class != IMAGE_SYM_CLASS_EXTERNAL
                            && symbol.storage_class != IMAGE_SYM_CLASS_WEAK_EXTERNAL
                        {
                            return None;
                        }
                        if let Ok(section) = usize::try_from(symbol.section_number - 1) {
                            let placement = prepared.placements[*oi][section];
                            let displaced = placement.local_only
                                && prepared.comdats[*oi][section]
                                    .is_some_and(|role| role.replaces_name(object.symbol_name(symbol)));
                            if !placement.dropped() && !displaced {
                                return None;
                            }
                        }
                        wanted.symbol(object, id.index())
                    }
                    Target::Input(..) | Target::Delay(..) => continue,
                };
                if name.0 == NO_ID {
                    others.push(name.1);
                } else {
                    wanted.want(name);
                }
            }
            Some(others)
        })
        .collect();
    // A weak or alternate name resolves through its fallback: want those too.
    let aliases: Vec<(&'a [u8], &'a [u8])> = (prepared.coff_weak_by_source.iter())
        .chain(&prepared.alternate_by_source)
        .map(|(&name, &fallback)| (name, fallback))
        .collect();
    let aliases: Vec<(Name<'a>, Name<'a>)> =
        par.iter(&aliases).map(|&(name, fallback)| (wanted.name(None, name), wanted.name(None, fallback))).collect();
    // Every name without an ID gets its place now, wanted or not.
    for others in others {
        wanted.others.extend(others?.into_iter().map(|name| (name, AtomicU64::new(WANTED))));
    }
    for &(id, name) in aliases.iter().flat_map(|(name, fallback)| [name, fallback]) {
        if id == NO_ID {
            wanted.others.entry(name).or_insert(AtomicU64::new(UNWANTED));
        }
    }
    let wanted = wanted;
    while par
        .iter(&aliases)
        .with_min_len(1024)
        .map(|&(name, fallback)| wanted.wanted(name) && wanted.want(fallback))
        .reduce(|| false, |a, b| a | b)
    {}
    // Each object's live definitions of the wanted names, in parallel: the
    // full resolver decides an absolute, common or second one.
    let refused = par.iter(objects).enumerate().any(|(oi, object)| {
        let ids = wanted.ids(object);
        object.externals().any(|(si, symbol)| {
            // Most are references (undefined, value 0): no definition.
            if symbol.section_number == 0 && symbol.value == 0 {
                return false;
            }
            let id = ids.map(|ids| ids[si]).filter(|&id| id != NO_ID);
            let name = id.map_or_else(|| wanted.symbol(object, si), |id| (id, &[]));
            let Some(slot) = wanted.slot(name).filter(|slot| slot.load(Relaxed) != UNWANTED) else {
                return false;
            };
            if symbol.section_number <= 0 {
                return true;
            }
            native(objects, prepared, oi, SymbolId::from_u32(si as u32)).is_some()
                && slot.swap((oi as u64) << 32 | si as u64, Relaxed) != WANTED
        })
    });
    if refused {
        return None;
    }
    let local_weak: FxHashSet<&[u8]> = prepared.local_weak.iter().map(|alias| alias.name).collect();
    // Names the resolver may define without a native definition: aliases,
    // commons, its lists and section symbols. Any other name with no
    // native definition, import or fallback is undefined: no CFG target.
    let aliases: FxHashSet<&[u8]> =
        prepared.weak_aliases.iter().chain(&prepared.directive_aliases).map(|&(name, _)| name).collect();
    let undefined = |name: &[u8]| {
        !SYNTHETIC.contains(&name)
            && !name.strip_prefix(b"_").is_some_and(|name| SYNTHETIC.contains(&name))
            && !name.starts_with(b".")
            && !prepared.common_place.contains_key(name)
            && !aliases.contains(name)
            && !local_weak.contains(name)
    };
    // The full resolver's `named`: a definition; else a weak name's
    // fallback, an import, then an /ALTERNATENAME target. A name that
    // resolves to none of them keeps the full resolver.
    let steps = prepared.coff_weak_by_source.len() + prepared.alternate_by_source.len();
    let by_name = |start: Name<'a>, kind: usize, typed: bool| -> Option<Option<u64>> {
        let (mut id, mut name) = start;
        for _ in 0..=steps {
            if let Some((oi, symbol)) = wanted.definition((id, name)) {
                let target = native(objects, prepared, oi, symbol)?;
                return Some((kind != 0 || target.executable && (!typed || target.function)).then_some(target.rva));
            }
            if local_weak.contains(name) {
                return None;
            }
            if let Some(&fallback) = prepared.coff_weak_by_source.get(name) {
                (id, name) = wanted.name(None, fallback);
                continue;
            }
            let imported = if kind == 1 {
                name.strip_prefix(b"__imp_").and_then(|name| imports.slots.get(name))
            } else {
                imports.thunks.get(name)
            };
            if let Some(&rva) = imported {
                return Some(Some(rva));
            }
            match prepared.alternate_by_source.get(name) {
                Some(&next) => (id, name) = wanted.name(None, next),
                None => return undefined(name).then_some(None),
            }
        }
        None
    };
    // Each table's targets, in parallel; any entry the full resolver must
    // decide makes the whole count its.
    let mut counts = Vec::with_capacity(tables.len());
    for (kind, table) in tables.into_iter().enumerate() {
        let targets: Vec<Option<Option<u64>>> = par
            .iter(table)
            .map(|entry| match entry {
                Target::Input(oi, id, explicit) => match native(objects, prepared, *oi, *id) {
                    Some(target) => {
                        Some((*explicit || kind != 0 || target.executable && target.function).then_some(target.rva))
                    }
                    None => {
                        let object = &objects[*oi];
                        let (id, name) = wanted.symbol(object, id.index());
                        by_name((id, name), kind, kind == 0 && !*explicit)
                            .map(|rva| rva.map(|rva| imports.seen_by(object, name, rva)))
                    }
                },
                Target::Named(name) => by_name(wanted.name(None, name), kind, kind == 0),
                Target::Delay(_, offset) => Some(
                    prepared
                        .delay_layout
                        .map(|layout| prepared.outsecs[layout.text.index()].rva + layout.text_off + offset),
                ),
            })
            .collect();
        if par.iter(&targets).any(Option::is_none) {
            return None;
        }
        let mut values: Vec<u64> = par.into_iter(targets).filter_map(Option::flatten).collect();
        par.sort_unstable(&mut values);
        values.dedup();
        counts.push(values.len());
    }
    Some(counts)
}
