//! Export thunks, lld-link's `ECExportThunkChunk`s: x64 code that enters an
//! ARM64EC function, for x64 callers the image cannot redirect otherwise
//! (the loader calling the entry point, a hybrid patchable function's
//! `EXP+f`, an exported function's `EXP+#f`). Each is a code-map x64 range,
//! a code range to an entry point, and a redirection from the thunk to its
//! function.
use bald_coff::CoffObject;
use bald_coff_types::IMAGE_FILE_MACHINE_AMD64 as AMD64;
use bald_coff_types::IMAGE_SYM_CLASS_EXTERNAL;
use bald_pe_arm64ec_order::{Range, chunk_machine};
use bald_pe_write_prepare::Prepared;
use bald_pe_write_types::InputSectionRef;
use rustc_hash::{FxHashMap, FxHashSet};

/// The section lld-link puts them in, after `.text`.
pub(crate) const SECTION: &[u8] = b".hexpthk";
/// Code, executable, readable.
pub(crate) const CHARACTERISTICS: u32 = 0x6000_0020;
pub(crate) const SIZE: u64 = CODE.len() as u64;
/// The thunk, whose `jmp` lld-link points at the function.
const CODE: [u8; 16] = [
    0x48, 0x8b, 0xc4, // movq %rsp, %rax
    0x48, 0x89, 0x58, 0x20, // movq %rbx, 0x20(%rax)
    0x55, // pushq %rbp
    0x5d, // popq %rbp
    0xe9, 0, 0, 0, 0, // jmp <function>
    0xcc, 0xcc, // int3
];
const JUMP: usize = 10;

/// One export thunk: the object symbol naming it `EXP+f`, if one does, its
/// function's section and offset, whether it is the entry point, and, for a
/// thunk an object defines rather than one in `.hexpthk`, its section and size.
pub(crate) struct Thunk {
    pub name: Option<(usize, usize)>,
    pub target: (InputSectionRef, u32),
    pub entry: bool,
    pub custom: Option<(InputSectionRef, u64)>,
    /// Its `EXP+` name, where no object names it.
    pub defines: Option<Vec<u8>>,
    /// The names of the exports whose export table entry it is, as the
    /// table lists them.
    pub exports: Vec<bstr::BString>,
}

/// The export thunks, in lld-link's order: each `EXP+f` an object references
/// whose hybrid patchable function `f$hp_target` the image keeps, then the
/// entry point's, when it is ARM64EC code, and each exported ARM64EC
/// function's (`EXP+` its ARM64EC spelling); then each live x64 `EXP+f` an
/// object defines itself, of `f$hp_target` or else of ARM64EC function `f`.
/// An export whose `EXP+` name a thunk has already goes through that one.
pub(crate) fn thunks(objects: &[CoffObject<'_>], prepared: &Prepared<'_>, entry: &[u8]) -> Vec<Thunk> {
    let mut references: Vec<(usize, usize, Vec<u8>)> = Vec::new();
    let mut defined_thunks: Vec<(usize, usize, Vec<u8>)> = Vec::new();
    let mut referenced_names: FxHashSet<&[u8]> = FxHashSet::default();
    let mut defined_names: FxHashSet<&[u8]> = FxHashSet::default();
    for (oi, object) in objects.iter().enumerate() {
        for (index, symbol) in object.symbols.iter().enumerate() {
            let name = object.symbol_name(&symbol);
            let Some(function) =
                name.strip_prefix(b"EXP+").filter(|_| symbol.storage_class == IMAGE_SYM_CLASS_EXTERNAL)
            else {
                continue;
            };
            let (list, names) = if symbol.section_number > 0 {
                (&mut defined_thunks, &mut defined_names)
            } else if symbol.section_number == 0 && symbol.value == 0 {
                (&mut references, &mut referenced_names)
            } else {
                continue;
            };
            if names.insert(name) {
                list.push((oi, index, function.to_vec()));
            }
        }
    }
    let defined_name = |(o, s, _): &(usize, usize, Vec<u8>)| objects[*o].symbol_name(&objects[*o].symbols.at(*s));
    references.retain(|reference| !defined_names.contains(defined_name(reference)));
    // The link makes its thunks in the order it meets their `EXP+` names:
    // the objects' references, then the entry point's and the exports'.
    let referenced: FxHashMap<&[u8], usize> =
        references.iter().enumerate().map(|(at, reference)| (defined_name(reference), at)).collect();
    let referenced = |name: &[u8]| referenced.get(name).copied();
    let hp = |function: &[u8]| [function, b"$hp_target"].concat();
    let targets: Vec<Vec<u8>> = (references.iter().chain(&defined_thunks))
        .flat_map(|(.., function)| [hp(function), function.clone()])
        .collect();
    // An ARM64EC object defines `f` as an alias of its `#f`.
    let ec_entry = bald_pe_arm64ec_names::mangled(entry).filter(|_| !entry.is_empty());
    let exports = function_exports(prepared);
    let export_targets: Vec<Vec<u8>> = (exports.iter())
        .flat_map(|(target, ..)| [target.to_vec()].into_iter().chain(bald_pe_arm64ec_names::mangled(target)))
        .collect();
    let names = targets.iter().chain(&export_targets).map(Vec::as_slice).chain([entry]);
    let defined = bald_pe_arm64ec_thunks::definitions(objects, &prepared.placements, names.chain(ec_entry.as_deref()));
    let mut thunks: Vec<Thunk> = (references.iter())
        .filter_map(|(object, symbol, function)| {
            let &(at, value, live) = defined.get(hp(function).as_slice())?;
            let target = (at, value);
            live.then_some(Thunk {
                name: Some((*object, *symbol)),
                target,
                entry: false,
                custom: None,
                defines: None,
                exports: Vec::new(),
            })
        })
        .collect();
    let mut ranks: Vec<usize> = (thunks.iter())
        .map(|thunk| {
            thunk.name.and_then(|(o, s)| referenced(objects[o].symbol_name(&objects[o].symbols.at(s)))).unwrap_or(0)
        })
        .collect();
    let mut made = |thunks: &mut Vec<Thunk>, name: Vec<u8>, target, rank| {
        let at = referenced(&name);
        ranks.push(at.unwrap_or(references.len() + rank));
        let symbol = at.map(|at| (references[at].0, references[at].1));
        thunks.push(Thunk {
            name: symbol,
            target,
            entry: false,
            custom: None,
            defines: Some(name),
            exports: Vec::new(),
        });
    };
    if let Some(&(at, value, true)) = defined.get(entry).or_else(|| defined.get(ec_entry.as_deref()?))
        && Range::of_section(&objects[at.object().index()], at.section().index()) == Range::Arm64Ec
    {
        let name = [b"EXP+".as_slice(), ec_entry.as_deref().unwrap_or(entry)].concat();
        match (thunks.iter_mut()).find(|thunk| {
            thunk.name.is_some_and(|(o, s)| objects[o].symbol_name(&objects[o].symbols.at(s)) == name.as_slice())
        }) {
            Some(thunk) => thunk.entry = true,
            None => {
                made(&mut thunks, name, (at, value), 0);
                thunks.last_mut().expect("the entry's thunk").entry = true;
            }
        }
    }
    let ec_code =
        |at: InputSectionRef| Range::of_section(&objects[at.object().index()], at.section().index()) == Range::Arm64Ec;
    let thunk_name = |thunk: &Thunk| -> Option<Vec<u8>> {
        match thunk.name {
            Some((o, s)) => Some(objects[o].symbol_name(&objects[o].symbols.at(s)).to_vec()),
            None => thunk.defines.clone(),
        }
    };
    let mut by_name: FxHashMap<Vec<u8>, usize> =
        thunks.iter().enumerate().rev().filter_map(|(at, thunk)| Some((thunk_name(thunk)?, at))).collect();
    // Exports an object's own thunk serves, by its name.
    let mut custom_exports: FxHashMap<Vec<u8>, Vec<bstr::BString>> = FxHashMap::default();
    for (rank, (target, table, name)) in exports.into_iter().enumerate() {
        if let Some(&at) = by_name.get(&name) {
            thunks[at].exports.push(table.into());
            continue;
        }
        if defined_names.contains(name.as_slice()) {
            custom_exports.entry(name).or_default().push(table.into());
            continue;
        }
        let mangled = bald_pe_arm64ec_names::mangled(target);
        let definition = defined.get(target).or_else(|| defined.get(mangled.as_deref()?));
        if let Some(&(at, value, true)) = definition.filter(|&&(at, ..)| ec_code(at)) {
            by_name.insert(name.clone(), thunks.len());
            made(&mut thunks, name, (at, value), rank + 1);
            thunks.last_mut().expect("the export's thunk").exports.push(table.into());
        }
    }
    let mut ranked: Vec<(usize, Thunk)> = ranks.into_iter().zip(thunks).collect();
    ranked.sort_by_key(|&(rank, _)| rank);
    let mut thunks: Vec<Thunk> = ranked.into_iter().map(|(_, thunk)| thunk).collect();
    // A thunk an object defines: lld-link takes an x64 section's `EXP+f` for one.
    for &(object, symbol, ref function) in &defined_thunks {
        let section = objects[object].symbols.at(symbol).section_number as usize - 1;
        let placement = &prepared.placements[object][section];
        let header = &objects[object].sections[section];
        if placement.dropped() || chunk_machine(objects[object].header.machine, header.characteristics) != AMD64 {
            continue;
        }
        let target = defined.get(hp(function).as_slice()).or_else(|| {
            defined.get(function.as_slice()).filter(|&&(at, ..)| {
                Range::of_section(&objects[at.object().index()], at.section().index()) == Range::Arm64Ec
            })
        });
        if let Some(&(at, value, true)) = target {
            let custom =
                Some((InputSectionRef::from_indices_unchecked(object, section), u64::from(header.contribution_size())));
            let name = objects[object].symbol_name(&objects[object].symbols.at(symbol));
            let exports = custom_exports.remove(name).unwrap_or_default();
            thunks.push(Thunk { name: None, target: (at, value), entry: false, custom, defines: None, exports });
        }
    }
    thunks
}

/// Each exported function's target and the `EXP+` name of its thunk, its
/// export name's ARM64EC spelling (lld-link's `maybeCreateECExportThunk`).
fn function_exports<'p>(prepared: &'p Prepared<'_>) -> Vec<(&'p [u8], &'p bstr::BStr, Vec<u8>)> {
    let mut exports: Vec<_> = (prepared.export_requests.iter())
        .filter(|request| !request.is_forwarder() && !request.data && !request.constant)
        .map(|request| {
            let name = bald_pe_arm64ec_imports::exports::thunk_name(&request.name);
            (request.target_name().as_slice(), request.table_name(), name)
        })
        .collect();
    // In the order the link met them, not the export table's.
    let rank: FxHashMap<&[u8], usize> =
        prepared.export_order.iter().enumerate().map(|(at, name)| (name.as_slice(), at)).rev().collect();
    exports.sort_by_key(|(.., name)| rank.get(name.as_slice()).copied().unwrap_or(usize::MAX));
    exports
}

/// A thunk's bytes, at `rva`, jumping to `target`.
pub(crate) fn code(rva: u64, target: u64) -> [u8; CODE.len()] {
    let mut code = CODE;
    let jump = target.wrapping_sub(rva + JUMP as u64 + 4) as u32;
    code[JUMP..JUMP + 4].copy_from_slice(&jump.to_le_bytes());
    code
}
