#![forbid(unsafe_code)]

//! Counts ordinary CFG targets without collecting every symbol in the link.

use bald_coff::CoffObject;
use bald_coff_types::{
    IMAGE_SCN_MEM_EXECUTE, IMAGE_SYM_CLASS_EXTERNAL, IMAGE_SYM_CLASS_SECTION, IMAGE_SYM_CLASS_WEAK_EXTERNAL, SymbolId,
};
use bald_pe_externals::Externals;
use bald_pe_image_layout::symbols::ImportAddresses;
use bald_pe_write_prepare::Prepared;
use rayon::iter::{IndexedParallelIterator as _, ParallelIterator as _};
use rustc_hash::{FxHashMap, FxHashSet};
use std::sync::atomic::{AtomicBool, Ordering::Relaxed};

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
            && prepared.comdats[oi][section].is_some_and(|role| role.replaces(object, id.index()))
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
#[derive(Clone, Copy)]
struct Name<'a> {
    id: u32,
    of: Named<'a>,
}

/// Where a name is: reading a symbol's is most of the cost of using it.
#[derive(Clone, Copy)]
enum Named<'a> {
    Bytes(&'a [u8]),
    Symbol(&'a CoffObject<'a>, u32),
}

impl<'a> Name<'a> {
    fn bytes(self) -> &'a [u8] {
        match self.of {
            Named::Bytes(name) => name,
            Named::Symbol(object, symbol) => object.symbol_name_of(symbol),
        }
    }
}

/// How many entries one job takes.
const CHUNK: usize = 1024;
const NO_ID: u32 = u32::MAX;

/// Which names are wanted: a flag for each that the link's symbols have,
/// found without hashing or comparing one, and a map of the few others.
struct Wanted<'a, 'e> {
    externals: &'e Externals<'e>,
    by_id: Vec<AtomicBool>,
    others: FxHashMap<&'a [u8], AtomicBool>,
}

impl<'a, 'e> Wanted<'a, 'e> {
    fn new(par: &bald_par::Par, externals: &'e Externals<'e>) -> Self {
        let count = externals.count();
        let by_id = par.into_iter(0..count).with_min_len(1 << 14).map(|_| AtomicBool::new(false)).collect();
        Self { externals, by_id, others: FxHashMap::default() }
    }

    /// `name` with its ID.
    fn name(&self, name: &'a [u8]) -> Name<'a> {
        Name { id: self.externals.id(name).unwrap_or(NO_ID), of: Named::Bytes(name) }
    }

    fn symbol(&self, object: &'a CoffObject<'a>, index: usize) -> Name<'a> {
        let ids = self.externals.table_ids(object);
        match ids.map(|ids| ids[index]).filter(|&id| id != NO_ID) {
            Some(id) => Name { id, of: Named::Symbol(object, index as u32) },
            None => self.name(object.symbol_name_of(index as u32)),
        }
    }

    /// Whether `name` is wanted, if it can be.
    fn slot(&self, name: Name<'_>) -> Option<&AtomicBool> {
        self.by_id.get(name.id as usize).or_else(|| self.others.get(name.bytes()))
    }

    fn wanted(&self, name: Name<'_>) -> bool {
        self.slot(name).is_some_and(|slot| slot.load(Relaxed))
    }

    /// Want `name`; one without an ID needs a place first (`want_others`).
    fn want(&self, name: Name<'_>) -> bool {
        // Most are repeats: do not take the line for those.
        let slot = self.slot(name).filter(|slot| !slot.load(Relaxed));
        slot.is_some_and(|slot| !slot.swap(true, Relaxed))
    }
}

/// Aliases, absolute or common definitions and ambiguous names retain the
/// full resolver. An input whose own symbol has no address (an undefined or
/// weak reference, or a copy in a dropped COMDAT) is looked up by name, as
/// the full resolver does: its one live native definition, else an import.
pub fn direct<'a, 'p: 'a>(
    par: &bald_par::Par,
    objects: &'a [CoffObject<'a>],
    prepared: &Prepared<'p>,
    tables: [&'a [Target]; 5],
    imports: &ImportAddresses,
) -> Option<Vec<usize>> {
    let mut wanted = Wanted::new(par, &prepared.externals);
    // Want every entry's name, in parallel; returns those without an ID.
    let others: Vec<Option<Vec<&'a [u8]>>> = (par.iter(&tables))
        .flat_map(|table| table.chunks(CHUNK).collect::<Vec<_>>())
        .map(|entries| {
            let mut others = Vec::new();
            for entry in entries {
                let name = match entry {
                    Target::Named(name) => wanted.name(name.as_slice()),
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
                                && prepared.comdats[*oi][section].is_some_and(|role| role.replaces(object, id.index()));
                            if !placement.dropped() && !displaced {
                                return None;
                            }
                        }
                        wanted.symbol(object, id.index())
                    }
                    Target::Input(..) | Target::Delay(..) => continue,
                };
                if name.id == NO_ID {
                    others.push(name.bytes());
                } else {
                    wanted.want(name);
                }
            }
            Some(others)
        })
        .collect();
    // A weak or alternate name resolves through its fallback: want those too.
    let symbols = &prepared.symbols;
    let aliases: Vec<(&'a [u8], &'a [u8])> = (symbols.coff_weak_by_source.iter())
        .chain(&symbols.alternate_by_source)
        .map(|(&name, &fallback)| (name, fallback))
        .collect();
    let aliases: Vec<(Name<'a>, Name<'a>)> =
        par.iter(&aliases).map(|&(name, fallback)| (wanted.name(name), wanted.name(fallback))).collect();
    // Every name without an ID gets its place now, wanted or not.
    for others in others {
        wanted.others.extend(others?.into_iter().map(|name| (name, AtomicBool::new(true))));
    }
    let unknown = par.iter(&aliases).filter(|(name, fallback)| name.id == NO_ID || fallback.id == NO_ID);
    for &(name, fallback) in unknown.collect::<Vec<_>>() {
        for name in [name, fallback].iter().filter(|name| name.id == NO_ID) {
            wanted.others.entry(name.bytes()).or_insert(AtomicBool::new(false));
        }
    }
    let wanted = wanted;
    while par
        .iter(&aliases)
        .with_min_len(1024)
        .map(|&(name, fallback)| wanted.wanted(name) && wanted.want(fallback))
        .reduce(|| false, |a, b| a | b)
    {}
    // The full resolver decides an absolute, common or second definition.
    let externals = &prepared.externals;
    let by_id = |id: u32| wanted.by_id[id as usize].load(Relaxed);
    let refused = externals.objects.iter().flat_map(|object| &object.others).any(|&(_, id)| by_id(id))
        || externals.repeated().iter().any(|&id| by_id(id));
    if refused {
        return None;
    }
    let local_weak: FxHashSet<&[u8]> = symbols.local_weak.iter().map(|alias| alias.name).collect();
    // Names the resolver may define without a native definition: aliases,
    // commons, its lists and section symbols. Any other name with no
    // native definition, import or fallback is undefined: no CFG target.
    let known: bald_par::Once<FxHashSet<&[u8]>> = bald_par::Once::new();
    let aliases = || {
        known.get_or_init(|| {
            symbols.weak_aliases.iter().chain(&symbols.directive_aliases).map(|&(name, _)| name).collect()
        })
    };
    let undefined = |name: &[u8]| {
        !SYNTHETIC.contains(&name)
            && !name.strip_prefix(b"_").is_some_and(|name| SYNTHETIC.contains(&name))
            && !name.starts_with(b".")
            && !symbols.common_place.contains_key(name)
            && !local_weak.contains(name)
            && !aliases().contains(name)
    };
    // The full resolver's `search`: a definition or an import's slot; else a
    // weak name's fallback, an import's thunk, then an /ALTERNATENAME target. A name that
    // resolves to none of them keeps the full resolver.
    let steps = symbols.alias_limit();
    let by_name = |start: Name<'a>, kind: usize, typed: bool| -> Option<Option<u64>> {
        let mut next = start;
        for _ in 0..=steps {
            if let Some((oi, symbol)) = externals.first(next.id)
                && let Some(target) = native(objects, prepared, oi, SymbolId::from_u32(symbol as u32))
            {
                return Some((kind != 0 || target.executable && (!typed || target.function)).then_some(target.rva));
            }
            let name = next.bytes();
            if local_weak.contains(name) {
                return None;
            }
            if name == b"__ImageBase" {
                return undefined(name).then_some(None);
            }
            if let Some(&slot) = name.strip_prefix(b"__imp_").and_then(|name| imports.slots.get(name)) {
                return Some((kind == 1).then_some(slot));
            }
            if let Some(&fallback) = symbols.coff_weak_by_source.get(name) {
                next = wanted.name(fallback);
                continue;
            }
            if kind != 1
                && let Some(&thunk) = imports.thunks.get(name)
            {
                return Some(Some(thunk));
            }
            match symbols.alternate_by_source.get(name) {
                Some(&alternate) => next = wanted.name(alternate),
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
                        let name = wanted.symbol(object, id.index());
                        by_name(name, kind, kind == 0 && !*explicit)
                            .map(|rva| rva.map(|rva| imports.seen_by(object, || name.bytes(), rva)))
                    }
                },
                Target::Named(name) => by_name(wanted.name(name), kind, kind == 0),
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
