//! ARM64EC entry thunks, as lld-link 23 links them. An ARM64EC object's
//! `.hybmp$x` section (`ObjFile::initializeECThunks`) pairs each function
//! with the entry thunk x64 code calls it through. A live function keeps its
//! thunk live, and the image holds the thunk's offset in the four bytes
//! ahead of the function (`SymbolTable::initializeECThunks`, the writer):
//! the function starts a COMDAT section, so that padding is the linker's.
//! The section's exit thunks name imports' thunks; guest exit entries name
//! nothing the linker uses.

use anyhow::{Result, bail};
use bald_coff::CoffObject;
use bald_coff_types::{IMAGE_SCN_LNK_COMDAT, IMAGE_SYM_CLASS_EXTERNAL, is_arm64ec};
use bald_pe_write_plan::Placement;
use bald_pe_write_types::InputSectionRef;
use rustc_hash::FxHashMap;

/// The `.hybmp$x` entry types (`Arm64ECThunkType`).
const GUEST_EXIT: u32 = 0;
const ENTRY: u32 = 1;
const EXIT: u32 = 4;
/// One `.hybmp$x` entry: source and destination symbol indexes, and type.
const ENTRY_SIZE: usize = 12;
/// The bytes ahead of a function that hold its entry thunk's offset.
pub const OFFSET_SIZE: u64 = 4;

/// A function and its entry thunk, by name, as a `.hybmp$x` pairs them.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct EntryThunk<'a> {
    pub function: &'a [u8],
    pub thunk: &'a [u8],
}

/// The entry thunks the ARM64EC objects' `.hybmp$x` sections name, in input
/// order, and a warning for each entry of a type lld-link does not know.
pub fn entry_thunks<'a>(objects: &'a [CoffObject<'a>]) -> Result<(Vec<EntryThunk<'a>>, Vec<String>)> {
    let (mut thunks, mut warnings) = (Vec::new(), Vec::new());
    for object in objects.iter().filter(|object| is_arm64ec(object.header.machine)) {
        for section in (0..object.sections.len()).filter(|&at| object.section_name_at(at) == b".hybmp$x") {
            let data = object.section_data(&object.sections[section]);
            if data.len() % ENTRY_SIZE != 0 {
                bail!("{}: .hybmp$x section of {} bytes is not a list of 12-byte entries", object.name, data.len());
            }
            for entry in data.as_chunks::<ENTRY_SIZE>().0 {
                let word = |at: usize| u32::from_le_bytes(entry[at..at + 4].try_into().unwrap());
                let name = |index: u32| -> Result<&'a [u8]> {
                    match object.symbols.get(index as usize) {
                        Some(symbol) => Ok(object.symbol_name(symbol)),
                        None => bail!("{}: .hybmp$x names symbol {index}, outside the symbol table", object.name),
                    }
                };
                match word(8) {
                    ENTRY => thunks.push(EntryThunk { function: name(word(0))?, thunk: name(word(4))? }),
                    EXIT | GUEST_EXIT => {}
                    other => warnings.push(format!("{}: ignoring .hybmp$x entry of unknown type {other}", object.name)),
                }
            }
        }
    }
    Ok((thunks, warnings))
}

/// The (function, entry thunk) sections `resolve` finds for the entry
/// thunks: /OPT:REF keeps a live function's thunk live (lld-link's markLive).
/// So too an export thunk `EXP+f` an object defines keeps hybrid patchable
/// function `f$hp_target` live (lld-link roots it).
pub fn edges<'a>(
    objects: &'a [CoffObject<'a>],
    resolve: impl Fn(&[u8]) -> Option<InputSectionRef>,
) -> Result<Vec<(InputSectionRef, InputSectionRef)>> {
    let (thunks, _) = entry_thunks(objects)?;
    let mut edges: Vec<_> =
        thunks.iter().filter_map(|thunk| Some((resolve(thunk.function)?, resolve(thunk.thunk)?))).collect();
    for object in objects {
        for symbol in
            object.symbols.iter().filter(|s| s.storage_class == IMAGE_SYM_CLASS_EXTERNAL && s.section_number > 0)
        {
            let name = object.symbol_name(symbol);
            if let Some(function) = name.strip_prefix(b"EXP+")
                && let Some(thunk) = resolve(name)
                && let Some(target) = resolve(&[function, b"$hp_target"].concat())
            {
                edges.push((thunk, target));
            }
        }
    }
    Ok(edges)
}

/// Undo the identical code folds of functions whose entry thunks differ, as
/// lld-link's ICF compares them (after the thunks' own folds): x64 callers
/// must reach each function through its own thunk. `kept` are the sections
/// COMDAT selection and /OPT:REF kept.
pub fn unfold_distinct_thunks<'a>(
    objects: &'a [CoffObject<'a>],
    kept: &[Vec<bool>],
    folds: &mut FxHashMap<InputSectionRef, InputSectionRef>,
) -> Result<()> {
    let (thunks, _) = entry_thunks(objects)?;
    if thunks.is_empty() || folds.is_empty() {
        return Ok(());
    }
    let wanted: rustc_hash::FxHashSet<&[u8]> = thunks.iter().flat_map(|t| [t.function, t.thunk]).collect();
    let mut defined: FxHashMap<&[u8], InputSectionRef> = FxHashMap::default();
    for (oi, object) in objects.iter().enumerate() {
        for symbol in object.symbols.iter().filter(|symbol| symbol.storage_class == IMAGE_SYM_CLASS_EXTERNAL) {
            let name = object.symbol_name(symbol);
            if let Some(section) = usize::try_from(symbol.section_number).ok().and_then(|n| n.checked_sub(1))
                && kept[oi].get(section) == Some(&true)
                && wanted.contains(name)
            {
                defined.entry(name).or_insert(InputSectionRef::from_indices_unchecked(oi, section));
            }
        }
    }
    let mut thunk_of = FxHashMap::default();
    for thunk in &thunks {
        if let (Some(&function), Some(&entry)) = (defined.get(thunk.function), defined.get(thunk.thunk)) {
            thunk_of.insert(function, entry);
        }
    }
    let class = |thunk: Option<&InputSectionRef>| thunk.map(|thunk| folds.get(thunk).copied().unwrap_or(*thunk));
    let distinct: Vec<InputSectionRef> = (folds.iter())
        .filter(|(folded, representative)| class(thunk_of.get(*folded)) != class(thunk_of.get(*representative)))
        .map(|(&folded, _)| folded)
        .collect();
    for folded in distinct {
        folds.remove(&folded);
    }
    Ok(())
}

/// Each name's definition COMDAT selection kept: its section, its offset
/// there, and whether /OPT:REF kept it too.
pub fn definitions<'a>(
    objects: &'a [CoffObject<'a>],
    placements: &[Vec<Placement>],
    names: impl IntoIterator<Item = &'a [u8]>,
) -> FxHashMap<&'a [u8], (InputSectionRef, u32, bool)> {
    let mut wanted: FxHashMap<&[u8], Option<_>> = names.into_iter().map(|n| (n, None)).collect();
    for (oi, object) in objects.iter().enumerate() {
        for symbol in &object.symbols {
            let Some(section) = usize::try_from(symbol.section_number).ok().and_then(|n| n.checked_sub(1)) else {
                continue;
            };
            if symbol.storage_class != IMAGE_SYM_CLASS_EXTERNAL
                || placements[oi].get(section).is_none_or(|p| p.discarded() || p.local_only)
            {
                continue;
            }
            if let Some(slot @ None) = wanted.get_mut(object.symbol_name(symbol)) {
                let live = !placements[oi][section].dropped();
                *slot = Some((InputSectionRef::from_indices_unchecked(oi, section), symbol.value, live));
            }
        }
    }
    wanted.into_iter().filter_map(|(name, definition)| Some((name, definition?))).collect()
}

/// The functions whose entry thunk's offset goes ahead of them, with that
/// thunk's name: each live function with a defined thunk. A function, live
/// or not, must start a COMDAT section, where the offset is padding the
/// linker adds.
pub fn padded_functions<'a>(
    objects: &'a [CoffObject<'a>],
    placements: &[Vec<Placement>],
    thunks: &[EntryThunk<'a>],
) -> Result<FxHashMap<InputSectionRef, &'a [u8]>> {
    let names = thunks.iter().flat_map(|thunk| [thunk.function, thunk.thunk]);
    let defined = definitions(objects, placements, names);
    let mut padded = FxHashMap::default();
    for thunk in thunks {
        let (Some(&(function, value, live)), true) = (defined.get(thunk.function), defined.contains_key(thunk.thunk))
        else {
            continue;
        };
        let section = &objects[function.object().index()].sections[function.section().index()];
        if section.characteristics & IMAGE_SCN_LNK_COMDAT == 0 || value != 0 {
            bail!(
                "ARM64EC function `{}` has an entry thunk but does not start a COMDAT section: no room for the \
                 thunk's offset ahead of it",
                String::from_utf8_lossy(thunk.function)
            );
        }
        if live {
            padded.insert(function, thunk.thunk);
        }
    }
    Ok(padded)
}
