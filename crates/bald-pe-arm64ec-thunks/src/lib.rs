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
use bald_coff_types::{IMAGE_SCN_LNK_COMDAT, IMAGE_SYM_CLASS_EXTERNAL, SymbolId, is_arm64ec};
use bald_pe_write_plan::Placement;
use bald_pe_write_types::{InputSectionRef, ObjectId};
use rustc_hash::FxHashMap;

/// The `.hybmp$x` entry types (`Arm64ECThunkType`).
const GUEST_EXIT: u32 = 0;
const ENTRY: u32 = 1;
const EXIT: u32 = 4;
/// One `.hybmp$x` entry: source and destination symbol indexes, and type.
const ENTRY_SIZE: usize = 12;
/// The bytes ahead of a function that hold its entry thunk's offset.
pub const OFFSET_SIZE: u64 = 4;

/// Keep the two COFF symbol indexes from one validated hybrid-map entry.
/// Clang emits these pairs for file-local functions too. Their names need
/// not be unique, even when both objects use the very same thunk spelling.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct EntryThunk {
    object: ObjectId,
    function: SymbolId,
    thunk: SymbolId,
}

#[derive(Clone, Copy)]
enum Target<'a> {
    External(&'a [u8]),
    Local(InputSectionRef, u32),
}

impl EntryThunk {
    fn targets<'a>(self, objects: &'a [CoffObject<'_>]) -> [Target<'a>; 2] {
        let oi = self.object.index();
        let object = &objects[oi];
        [self.function, self.thunk].map(|index| {
            let symbol = &object.symbols[index.index()];
            if symbol.storage_class != IMAGE_SYM_CLASS_EXTERNAL && symbol.section_number > 0 {
                let input = InputSectionRef::from_indices_unchecked(oi, symbol.section_number as usize - 1);
                Target::Local(input, symbol.value)
            } else {
                Target::External(object.symbol_name(symbol))
            }
        })
    }
}

impl Target<'_> {
    fn resolve<T>(
        self,
        external: impl FnOnce(&[u8]) -> Option<T>,
        local: impl FnOnce(InputSectionRef, u32) -> Option<T>,
    ) -> Option<T> {
        match self {
            Self::External(name) => external(name),
            Self::Local(input, value) => local(input, value),
        }
    }
}

fn external_names<'a>(objects: &'a [CoffObject<'_>], thunks: &[EntryThunk]) -> impl Iterator<Item = &'a [u8]> {
    thunks.iter().flat_map(|t| t.targets(objects)).filter_map(|target| match target {
        Target::External(name) => Some(name),
        Target::Local(..) => None,
    })
}

/// The entry thunks the ARM64EC objects' `.hybmp$x` sections name, in input
/// order, and a warning for each entry of a type lld-link does not know.
pub fn entry_thunks(objects: &[CoffObject<'_>]) -> Result<(Vec<EntryThunk>, Vec<String>)> {
    let (thunks, _, warnings) = hybrid_map(objects)?;
    Ok((thunks, warnings))
}

/// Each function import's exit thunk, by the import's name: the
/// `.hybmp$x` exit thunk of its x64 thunk's name `f`, else of `__imp_f`, the
/// last an object names (lld-link's `SymbolTable::initializeECThunks`).
pub fn import_exit_thunks<'a, 'n>(
    objects: &'a [CoffObject<'a>],
    imports: impl Iterator<Item = &'n [u8]>,
) -> Result<FxHashMap<&'n [u8], &'a [u8]>> {
    let (_, exits, _) = hybrid_map(objects)?;
    if exits.is_empty() {
        return Ok(FxHashMap::default());
    }
    let exits: FxHashMap<&[u8], &[u8]> = exits.into_iter().collect();
    Ok(imports
        .filter_map(|name| {
            let thunk = exits.get(name).or_else(|| exits.get([b"__imp_".as_slice(), name].concat().as_slice()))?;
            Some((name, *thunk))
        })
        .collect())
}

/// The `.hybmp$x` entry pairs, named exits, and warnings.
type HybridMap<'a> = (Vec<EntryThunk>, Vec<(&'a [u8], &'a [u8])>, Vec<String>);
fn hybrid_map<'a>(objects: &'a [CoffObject<'a>]) -> Result<HybridMap<'a>> {
    let (mut thunks, mut exits, mut warnings) = (Vec::new(), Vec::new(), Vec::new());
    for (oi, object) in objects.iter().enumerate().filter(|(_, object)| is_arm64ec(object.header.machine)) {
        for section in (0..object.sections.len()).filter(|&at| object.section_name_at(at) == b".hybmp$x") {
            let data = object.section_data(&object.sections[section]);
            if data.len() % ENTRY_SIZE != 0 {
                bail!("{}: .hybmp$x section of {} bytes is not a list of 12-byte entries", object.name, data.len());
            }
            for entry in data.as_chunks::<ENTRY_SIZE>().0 {
                let word = |at: usize| u32::from_le_bytes(entry[at..at + 4].try_into().unwrap());
                let symbol = |index: u32| -> Result<SymbolId> {
                    if index as usize >= object.symbols.len() {
                        bail!("{}: .hybmp$x names symbol {index}, outside the symbol table", object.name);
                    }
                    Ok(SymbolId::from_u32(index))
                };
                match word(8) {
                    ENTRY => thunks.push(EntryThunk {
                        object: ObjectId::from_usize_unchecked(oi),
                        function: symbol(word(0))?,
                        thunk: symbol(word(4))?,
                    }),
                    EXIT => {
                        exits.push((object.symbol_name_at(symbol(word(0))?), object.symbol_name_at(symbol(word(4))?)))
                    }
                    GUEST_EXIT => {}
                    other => warnings.push(format!("{}: ignoring .hybmp$x entry of unknown type {other}", object.name)),
                }
            }
        }
    }
    Ok((thunks, exits, warnings))
}

/// The (function, entry thunk) sections `resolve` finds for the entry
/// thunks: /OPT:REF keeps a live function's thunk live (lld-link's markLive).
/// So too an export thunk `EXP+f` an object defines keeps hybrid patchable
/// function `f$hp_target` live (lld-link roots it), and a section naming a
/// function import keeps the import's exit thunk live. With no source, the
/// target is a root: the call helper of the `imports`' functions.
pub fn edges<'a>(
    objects: &'a [CoffObject<'a>],
    kept: &[Vec<bool>],
    (imports, exports): (&[(&[u8], u16)], &[bald_pe_export_request::ExportRequest]),
    resolve: impl Fn(&[u8]) -> Option<InputSectionRef>,
) -> Result<Vec<(Option<InputSectionRef>, InputSectionRef)>> {
    let (thunks, _) = entry_thunks(objects)?;
    let local = |s: InputSectionRef, _| kept[s.object().index()][s.section().index()].then_some(s);
    let mut edges: Vec<_> = thunks
        .iter()
        .filter_map(|pair| {
            let [function, entry] = pair.targets(objects);
            Some((Some(function.resolve(&resolve, local)?), entry.resolve(&resolve, local)?))
        })
        .collect();
    // An exported function's own export thunk, `EXP+` its ARM64EC
    // spelling, is a root (lld-link's `maybeCreateECExportThunk`).
    for export in exports.iter().filter(|export| !export.is_forwarder() && !export.data && !export.constant) {
        let name = bald_pe_arm64ec_names::mangled(&export.name).unwrap_or_else(|| export.name.to_vec());
        edges.extend(resolve(&[b"EXP+".as_slice(), &name].concat()).map(|thunk| (None, thunk)));
    }
    let functions = || imports.iter().filter(|&&(_, kind)| kind == bald_pe_arm64ec_imports::CODE);
    if functions().next().is_some() {
        edges.extend(resolve(bald_pe_arm64ec_imports::ICALL_HELPER).map(|helper| (None, helper)));
        edges.extend(import_edges(
            objects,
            imports,
            import_exit_thunks(objects, functions().map(|&(name, _)| name))?,
            &resolve,
        ));
    }
    for object in objects {
        for symbol in
            object.symbols.iter().filter(|s| s.storage_class == IMAGE_SYM_CLASS_EXTERNAL && s.section_number > 0)
        {
            let name = object.symbol_name(symbol);
            if let Some(function) = name.strip_prefix(b"EXP+")
                && let Some(thunk) = resolve(name)
                && let Some(target) = resolve(&[function, b"$hp_target"].concat())
            {
                edges.push((Some(thunk), target));
            }
        }
    }
    Ok(edges)
}

/// Each (section, exit thunk) pair of a section that names a function
/// import, by any name the import defines, and the import's exit thunk.
fn import_edges(
    objects: &[CoffObject<'_>],
    imports: &[(&[u8], u16)],
    exits: FxHashMap<&[u8], &[u8]>,
    resolve: &impl Fn(&[u8]) -> Option<InputSectionRef>,
) -> Vec<(Option<InputSectionRef>, InputSectionRef)> {
    let exits: FxHashMap<&[u8], InputSectionRef> =
        exits.into_iter().filter_map(|(import, thunk)| Some((import, resolve(thunk)?))).collect();
    if exits.is_empty() {
        return Vec::new();
    }
    let kinds: FxHashMap<&[u8], u16> = imports.iter().copied().collect();
    let mut edges = Vec::new();
    for (oi, object) in objects.iter().enumerate() {
        // Each undefined symbol's exit thunk, looked up once.
        let mut thunk_of: FxHashMap<usize, Option<InputSectionRef>> = FxHashMap::default();
        for section in 0..object.sections.len() {
            let mut targets: Vec<InputSectionRef> = object
                .relocs(section)
                .filter_map(|relocation| {
                    let index = relocation.symbol.index();
                    *thunk_of.entry(index).or_insert_with(|| {
                        let symbol = object.symbols.get(index).filter(|symbol| symbol.section_number == 0)?;
                        let (import, _) =
                            bald_pe_arm64ec_imports::classify(object.symbol_name(symbol), |n| kinds.get(n).copied())?;
                        exits.get(import.as_ref()).copied()
                    })
                })
                .collect();
            targets.sort_unstable();
            targets.dedup();
            let from = InputSectionRef::from_indices_unchecked(oi, section);
            edges.extend(targets.into_iter().map(|thunk| (Some(from), thunk)));
        }
    }
    edges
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
    if folds.is_empty() {
        return Ok(());
    }
    let (thunks, _) = entry_thunks(objects)?;
    if thunks.is_empty() {
        return Ok(());
    }
    let defined = selected_definitions(objects, external_names(objects, &thunks), |oi, si| {
        kept[oi].get(si).copied().filter(|&keep| keep)
    });
    let external = |name: &[u8]| defined.get(name).map(|&(s, value, _)| (s, value));
    let local = |s: InputSectionRef, value| kept[s.object().index()][s.section().index()].then_some((s, value));
    let mut thunk_of = FxHashMap::default();
    for pair in &thunks {
        let [function, entry] = pair.targets(objects);
        if let (Some((function, _)), Some(entry)) = (function.resolve(external, local), entry.resolve(external, local))
        {
            thunk_of.insert(function, entry);
        }
    }
    // Two symbols at different offsets in the same folded section still
    // denote different entry paths.
    let class = |thunk: Option<&(InputSectionRef, u32)>| {
        thunk.map(|&(input, value)| (folds.get(&input).copied().unwrap_or(input), value))
    };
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
    selected_definitions(objects, names, |oi, si| {
        let p = placements[oi].get(si)?;
        (!p.discarded() && !p.local_only).then(|| !p.dropped())
    })
}

fn selected_definitions<'a>(
    objects: &'a [CoffObject<'_>],
    names: impl IntoIterator<Item = &'a [u8]>,
    selected: impl Fn(usize, usize) -> Option<bool>,
) -> FxHashMap<&'a [u8], (InputSectionRef, u32, bool)> {
    let mut wanted: rustc_hash::FxHashSet<_> = names.into_iter().collect();
    if wanted.is_empty() {
        return FxHashMap::default();
    }
    let mut defined = FxHashMap::default();
    defined.reserve(wanted.len());
    'objects: for (oi, object) in objects.iter().enumerate() {
        for symbol in &object.symbols {
            if symbol.storage_class != IMAGE_SYM_CLASS_EXTERNAL || symbol.section_number <= 0 {
                continue;
            }
            let si = symbol.section_number as usize - 1;
            let Some(live) = selected(oi, si) else { continue };
            let name = object.symbol_name(symbol);
            if wanted.remove(name) {
                defined.insert(name, (InputSectionRef::from_indices_unchecked(oi, si), symbol.value, live));
                if wanted.is_empty() {
                    break 'objects;
                }
            }
        }
    }
    defined
}

/// Each live function and the selected section and offset of its entry thunk.
/// A function, live or not, must start a COMDAT section, where the offset is
/// padding the linker adds.
pub fn padded_functions(
    objects: &[CoffObject<'_>],
    placements: &[Vec<Placement>],
    thunks: &[EntryThunk],
) -> Result<FxHashMap<InputSectionRef, (InputSectionRef, u32)>> {
    let defined = definitions(objects, placements, external_names(objects, thunks));
    let external = |name: &[u8]| defined.get(name).copied();
    let local = |input: InputSectionRef, value| {
        let p = &placements[input.object().index()][input.section().index()];
        (!p.discarded()).then(|| (input, value, !p.dropped()))
    };
    let mut padded = FxHashMap::default();
    for pair in thunks {
        let [from, to] = pair.targets(objects);
        let (Some((function, value, live)), Some((entry, offset, _))) =
            (from.resolve(external, local), to.resolve(external, local))
        else {
            continue;
        };
        let section = &objects[function.object().index()].sections[function.section().index()];
        if section.characteristics & IMAGE_SCN_LNK_COMDAT == 0 || value != 0 {
            let name = objects[pair.object.index()].symbol_name_at(pair.function);
            bail!(
                "ARM64EC function `{}` has an entry thunk but does not start a COMDAT section: no room for the \
                 thunk's offset ahead of it",
                String::from_utf8_lossy(name)
            );
        }
        if live {
            padded.insert(function, (entry, offset));
        }
    }
    Ok(padded)
}
