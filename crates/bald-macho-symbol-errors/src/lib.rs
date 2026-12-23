//! The errors for symbols a link defines nowhere or more than once: all of
//! them, up to `--error-limit`, each with the places it is referenced from
//! or defined in, as ld64.lld lists them.
pub mod places;

use bald_macho_ids::{AtomId, InputSymbolId, ObjectId, SymbolId};
use bald_macho_input::MachoObject;
use bald_macho_names::{NameId, NameTable, ObjectNames, diagnostic_symbol};
use bald_macho_types::{SectionKind, Segment};
use places::Places;
use rayon::prelude::*;
use rustc_hash::FxHashMap;

/// References listed for one symbol before the rest are only counted.
const LISTED: usize = 3;

/// An undefined name something other than a relocation asks for, and what
/// asks for it (`-u`, the entry point).
pub type Root = (Vec<u8>, &'static str);

pub struct Undefined<'a> {
    pub objects: &'a [MachoObject<'a>],
    pub live: Option<&'a bald_macho_live_state::LiveSections>,
    /// Whether an atom is in the image: the losing copy of a weak
    /// definition refers to nothing.
    pub applied: &'a (dyn Fn(AtomId) -> bool + Sync),
    pub names: &'a NameTable<'a>,
    pub object_names: &'a ObjectNames,
    /// Whether the link defines or imports a name.
    pub provided: &'a (dyn Fn(NameId) -> bool + Sync),
    pub roots: &'a [Root],
    /// Personality routines compact unwind records name.
    pub personalities: &'a [(NameId, ObjectId)],
    pub demangle: bool,
    pub error_limit: usize,
}

/// One object's references to an undefined name: the first `LISTED` as
/// (section, offset), and how many there are.
struct Found {
    name: NameId,
    sites: Vec<(usize, u64)>,
    count: usize,
}

struct Symbol<'a> {
    name: &'a [u8],
    roots: Vec<&'static str>,
    /// (object, section, offset)
    sites: Vec<(usize, usize, u64)>,
    personality: Option<usize>,
    count: usize,
}

/// Where in `symbols` the entry for `name` is, added if it is new.
fn entry<'a>(symbols: &mut Vec<Symbol<'a>>, known: &mut FxHashMap<&'a [u8], usize>, name: &'a [u8]) -> usize {
    *known.entry(name).or_insert_with(|| {
        symbols.push(Symbol { name, roots: Vec::new(), sites: Vec::new(), personality: None, count: 0 });
        symbols.len() - 1
    })
}

/// The undefined symbols of a link: roots first, then in the order the
/// inputs first refer to them. None if every reference is provided for.
#[cold]
pub fn undefined(par: &bald_par::Par, inputs: Undefined<'_>) -> Option<anyhow::Error> {
    let found: Vec<Vec<Found>> =
        par.iter(inputs.objects).enumerate().map(|(index, object)| references(&inputs, index, object)).collect();
    let mut symbols: Vec<Symbol<'_>> = Vec::new();
    let mut known: FxHashMap<&[u8], usize> = FxHashMap::default();
    for (name, source) in inputs.roots {
        let at = entry(&mut symbols, &mut known, name);
        if !symbols[at].roots.contains(source) {
            symbols[at].roots.push(source);
        }
    }
    for (object, references) in found.into_iter().enumerate() {
        for Found { name, sites, count } in references {
            let at = entry(&mut symbols, &mut known, &inputs.names[name]);
            let symbol = &mut symbols[at];
            symbol.count += count;
            let room = LISTED - symbol.sites.len();
            symbol.sites.extend(sites.into_iter().take(room).map(|(section, offset)| (object, section, offset)));
        }
    }
    for &(name, object) in inputs.personalities {
        let at = entry(&mut symbols, &mut known, &inputs.names[name]);
        symbols[at].personality.get_or_insert(object.index());
    }
    let mut places = Places::new(inputs.objects, inputs.demangle);
    let messages = limited(symbols.iter(), inputs.error_limit, |symbol| {
        let mut text = format!("undefined symbol: {}", diagnostic_symbol(symbol.name, inputs.demangle));
        for root in &symbol.roots {
            text.push_str(&format!("\n>>> referenced by {root}"));
        }
        for &(object, section, offset) in &symbol.sites {
            text.push_str(&format!("\n>>> referenced by {}", places.reference(object, section, offset)));
        }
        if let Some(object) = symbol.personality {
            text.push_str(&format!("\n>>> referenced by {}:(compact unwind)", inputs.objects[object].name));
        }
        if symbol.count > symbol.sites.len() {
            text.push_str(&format!("\n>>> referenced {} more times", symbol.count - symbol.sites.len()));
        }
        text
    });
    if messages.is_empty() {
        return None;
    }
    Some(bald_error::resolution(messages.join("\n\n")))
}

/// The undefined names the live sections of `object` refer to, in order.
fn references(inputs: &Undefined<'_>, index: usize, object: &MachoObject<'_>) -> Vec<Found> {
    let object_id = ObjectId::from_usize_unchecked(index);
    let mut found: Vec<Found> = Vec::new();
    // Per symbol of the object: where in `found` its name is, or none if
    // it is provided.
    let mut known: FxHashMap<u32, Option<usize>> = FxHashMap::default();
    for (section_index, section) in object.sections.iter().enumerate() {
        let atom = AtomId::from_indices_unchecked(index, section_index);
        if section.is_section(SectionKind::CompactUnwind)
            || section.in_segment(Segment::Ld)
            || section.in_segment(Segment::Llvm)
            || section.in_segment(Segment::Dwarf)
            || section.is_addrsig()
            || inputs.live.is_some_and(|live| live.get(atom) != Some(true))
            || !(inputs.applied)(atom)
        {
            continue;
        }
        for relocation in section.relocs.iter().filter(|relocation| relocation.is_extern()) {
            let at = *known.entry(relocation.symbolnum()).or_insert_with(|| {
                let id = SymbolId::from_raw(relocation.symbolnum());
                let symbol = &object.symbols[id.index()];
                if symbol.is_defined_sect() || symbol.is_absolute() {
                    return None;
                }
                let name = inputs.object_names.get(InputSymbolId::new(object_id, id));
                if (inputs.provided)(name) {
                    return None;
                }
                // Two symbols of an object can share a name once aliases
                // are followed.
                Some(found.iter().position(|found| found.name == name).unwrap_or_else(|| {
                    found.push(Found { name, sites: Vec::new(), count: 0 });
                    found.len() - 1
                }))
            });
            let Some(at) = at else { continue };
            let found = &mut found[at];
            found.count += 1;
            if found.sites.len() < LISTED {
                found.sites.push((section_index, relocation.r_address as u64));
            }
        }
    }
    found
}

/// The names two of `definitions` (each object's external definitions, by
/// symbol index) define strongly, with every place that does.
#[cold]
pub fn duplicates(
    objects: &[MachoObject<'_>],
    object_names: &ObjectNames,
    definitions: &[Vec<usize>],
    demangle: bool,
    error_limit: usize,
) -> anyhow::Error {
    let mut first: FxHashMap<NameId, (usize, usize)> = FxHashMap::default();
    let mut repeated: FxHashMap<NameId, usize> = FxHashMap::default();
    let mut symbols: Vec<Vec<(usize, usize)>> = Vec::new();
    for (index, (object, definitions)) in objects.iter().zip(definitions).enumerate() {
        for &symbol in definitions.iter().filter(|&&symbol| !object.symbols[symbol].is_weak_def()) {
            let name = object_names.get(InputSymbolId::from_indices_unchecked(index, symbol));
            let Some(&original) = first.get(&name) else {
                first.insert(name, (index, symbol));
                continue;
            };
            let at = *repeated.entry(name).or_insert_with(|| {
                symbols.push(vec![original]);
                symbols.len() - 1
            });
            symbols[at].push((index, symbol));
        }
    }
    let mut places = Places::new(objects, demangle);
    let messages = limited(symbols.iter(), error_limit, |places_defining| {
        let (object, symbol) = places_defining[0];
        let name = objects[object].sym_name(&objects[object].symbols[symbol]);
        let mut text = format!("duplicate symbol: {}", diagnostic_symbol(name, demangle));
        for &(object, symbol) in places_defining {
            text.push_str(&format!("\n>>> defined in {}", places.definition(object, symbol)));
        }
        text
    });
    bald_error::resolution(messages.join("\n\n"))
}

/// The names two bitcode inputs define strongly. Each input is its name and
/// its symbols with their libLTO attributes.
#[cold]
pub fn bitcode_duplicates<'a>(
    inputs: impl IntoIterator<Item = (&'a str, &'a Vec<(Vec<u8>, u32)>)>,
    demangle: bool,
    error_limit: usize,
) -> Option<anyhow::Error> {
    let mut symbols: Vec<(&[u8], Vec<&str>)> = Vec::new();
    let mut known: FxHashMap<&[u8], usize> = FxHashMap::default();
    for (file, definitions) in inputs {
        for (name, _) in definitions.iter().filter(|(_, attributes)| attributes & 0x700 == 0x100) {
            let at = *known.entry(name).or_insert_with(|| {
                symbols.push((name, Vec::new()));
                symbols.len() - 1
            });
            symbols[at].1.push(file);
        }
    }
    symbols.retain(|(_, files)| files.len() > 1);
    let messages = limited(symbols.iter(), error_limit, |(name, files)| {
        let name = diagnostic_symbol(name, demangle);
        format!("duplicate symbol: {name}\n>>> defined in {}", files.join("\n>>> defined in "))
    });
    (!messages.is_empty()).then(|| bald_error::resolution(messages.join("\n\n")))
}

/// `message` of the first `limit` items (0 for all), and a line for the rest.
fn limited<T>(items: impl ExactSizeIterator<Item = T>, limit: usize, message: impl FnMut(T) -> String) -> Vec<String> {
    let limit = if limit == 0 { usize::MAX } else { limit };
    let dropped = items.len().saturating_sub(limit);
    let mut messages: Vec<String> = items.take(limit).map(message).collect();
    if dropped != 0 {
        messages.push(format!("too many errors emitted, stopping now (use --error-limit=0 to see all {dropped} more)"));
    }
    messages
}
