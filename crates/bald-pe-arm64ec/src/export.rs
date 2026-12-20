//! Export thunks, lld-link's `ECExportThunkChunk`s: x64 code that enters an
//! ARM64EC function, for x64 callers the image cannot redirect otherwise
//! (the loader calling the entry point, a hybrid patchable function's
//! `EXP+f`). Each is a code-map x64 range, a code range to an entry point,
//! and a redirection from the thunk to its function.
use bald_coff::CoffObject;
use bald_coff_types::IMAGE_FILE_MACHINE_AMD64 as AMD64;
use bald_coff_types::IMAGE_SYM_CLASS_EXTERNAL;
use bald_pe_arm64ec_order::{Range, chunk_machine};
use bald_pe_write_prepare::Prepared;
use bald_pe_write_types::InputSectionRef;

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
}

/// The export thunks, in lld-link's order: each `EXP+f` an object references
/// whose hybrid patchable function `f$hp_target` the image keeps, then the
/// entry point's, when it is ARM64EC code; then each live x64 `EXP+f` an
/// object defines itself, of `f$hp_target` or else of ARM64EC function `f`.
pub(crate) fn thunks(objects: &[CoffObject<'_>], prepared: &Prepared<'_>, entry: &[u8]) -> Vec<Thunk> {
    let mut references: Vec<(usize, usize, Vec<u8>)> = Vec::new();
    let mut defined_thunks: Vec<(usize, usize, Vec<u8>)> = Vec::new();
    for (oi, object) in objects.iter().enumerate() {
        for (index, symbol) in object.symbols.iter().enumerate() {
            let name = object.symbol_name(symbol);
            let Some(function) =
                name.strip_prefix(b"EXP+").filter(|_| symbol.storage_class == IMAGE_SYM_CLASS_EXTERNAL)
            else {
                continue;
            };
            let list = if symbol.section_number > 0 {
                &mut defined_thunks
            } else if symbol.section_number == 0 && symbol.value == 0 {
                &mut references
            } else {
                continue;
            };
            if !list.iter().any(|(o, s, _)| objects[*o].symbol_name(&objects[*o].symbols[*s]) == name) {
                list.push((oi, index, function.to_vec()));
            }
        }
    }
    let defined_name = |(o, s, _): &(usize, usize, Vec<u8>)| objects[*o].symbol_name(&objects[*o].symbols[*s]);
    references
        .retain(|reference| !defined_thunks.iter().any(|defined| defined_name(defined) == defined_name(reference)));
    let hp = |function: &[u8]| [function, b"$hp_target"].concat();
    let targets: Vec<Vec<u8>> = (references.iter().chain(&defined_thunks))
        .flat_map(|(.., function)| [hp(function), function.clone()])
        .collect();
    // An ARM64EC object defines `f` as an alias of its `#f`.
    let ec_entry = bald_pe_arm64ec_names::mangled(entry).filter(|_| !entry.is_empty());
    let names = targets.iter().map(Vec::as_slice).chain([entry]);
    let defined = bald_pe_arm64ec_thunks::definitions(objects, &prepared.placements, names.chain(ec_entry.as_deref()));
    let mut thunks: Vec<Thunk> = (references.iter())
        .filter_map(|(object, symbol, function)| {
            let &(at, value, live) = defined.get(hp(function).as_slice())?;
            let target = (at, value);
            live.then_some(Thunk { name: Some((*object, *symbol)), target, entry: false, custom: None })
        })
        .collect();
    if let Some(&(at, value, true)) = defined.get(entry).or_else(|| defined.get(ec_entry.as_deref()?))
        && Range::of_section(&objects[at.object().index()], at.section().index()) == Range::Arm64Ec
    {
        let name = [b"EXP+".as_slice(), ec_entry.as_deref().unwrap_or(entry)].concat();
        match (thunks.iter_mut()).find(|thunk| {
            thunk.name.is_some_and(|(o, s)| objects[o].symbol_name(&objects[o].symbols[s]) == name.as_slice())
        }) {
            Some(thunk) => thunk.entry = true,
            None => thunks.push(Thunk { name: None, target: (at, value), entry: true, custom: None }),
        }
    }
    // A thunk an object defines: lld-link takes an x64 section's `EXP+f` for one.
    for &(object, symbol, ref function) in &defined_thunks {
        let section = objects[object].symbols[symbol].section_number as usize - 1;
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
            thunks.push(Thunk { name: None, target: (at, value), entry: false, custom });
        }
    }
    thunks
}

/// A thunk's bytes, at `rva`, jumping to `target`.
pub(crate) fn code(rva: u64, target: u64) -> [u8; CODE.len()] {
    let mut code = CODE;
    let jump = target.wrapping_sub(rva + JUMP as u64 + 4) as u32;
    code[JUMP..JUMP + 4].copy_from_slice(&jump.to_le_bytes());
    code
}
