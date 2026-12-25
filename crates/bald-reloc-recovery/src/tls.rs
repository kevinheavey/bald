use bald_input_types::{FileRef, GlobalId, SectionRelocationId};
use bald_resolve_types::{Definition, Resolution};

/// Whether an absolute word naming global `index` is a non-interposable
/// TLS offset, written statically.
#[inline]
fn tls_global(files: &[FileRef], resolution: &Resolution, global_flags: &[u8], index: usize) -> bool {
    let resolved = &resolution.globals[index];
    // Resolution marks every global with an STT_TLS definition; the rest
    // (nearly every absolute word) need neither scattered read.
    resolved.tls & bald_resolve_types::TLS_REFERENCE != 0
        && global_flags[index] & bald_reloc_scan::GF_INTERPOSABLE == 0
        && matches!(resolved.def, Definition::Section(origin)
            if files[origin.file.index()].symbols[origin.sym.index()].sym_type() == bald_elf_types::STT_TLS)
}

/// The globals whose absolute words [`retain`] drops, one bit each.
pub fn tls_globals(par: &bald_par::Par, files: &[FileRef], resolution: &Resolution, global_flags: &[u8]) -> Vec<u64> {
    use rayon::prelude::*;
    par.chunks(&resolution.globals, 64)
        .enumerate()
        .map(|(word, globals)| {
            (0..globals.len()).fold(0u64, |bits, bit| {
                bits | u64::from(tls_global(files, resolution, global_flags, word * 64 + bit)) << bit
            })
        })
        .collect()
}

/// Whether [`retain`] keeps every absolute word of `file`: the file holds
/// no TLS symbol of its own and names none of `tls_globals`. Proving that
/// reads none of its relocations.
pub fn keeps_all(files: &[FileRef], resolution: &Resolution, tls_globals: &[u64], file: usize) -> bool {
    let named = |global: &GlobalId| tls_globals[global.index() / 64] >> (global.index() % 64) & 1 != 0;
    files[file].symbol_features.tls_symbols() == Some(false) && !resolution.file_globals[file].iter().any(named)
}

/// Drop `file`'s absolute words whose target is a non-interposable TLS
/// symbol: their offsets are written statically, with no dynamic relocation.
pub fn retain(
    files: &[FileRef],
    resolution: &Resolution,
    global_flags: &[u8],
    file: usize,
    sites: &mut Vec<SectionRelocationId>,
) {
    let object = files[file];
    let arch = bald_elf_types::Arch::from_machine(object.e_machine);
    sites.retain(|&site| !names_offset(files, resolution, global_flags, (file, object), arch, site));
}

/// Whether the word at `site` holds the offset of a non-interposable TLS symbol.
#[inline(always)]
fn names_offset(
    files: &[FileRef],
    resolution: &Resolution,
    global_flags: &[u8],
    (file, object): (usize, FileRef),
    arch: Option<bald_elf_types::Arch>,
    site: SectionRelocationId,
) -> bool {
    let relocation = object.relas_for(site.section().index()).unwrap().at(site.relocation().index());
    // Absolute IE operands name the GOT slot and still need load bias.
    if arch.is_some_and(|arch| bald_reloc::got_address_site(arch, relocation.rtype())) {
        return false;
    }
    let symbol = relocation.sym() as usize;
    if symbol < object.first_global {
        object.symbols[symbol].sym_type() == bald_elf_types::STT_TLS
    } else {
        let global = resolution.file_globals[file][symbol - object.first_global];
        tls_global(files, resolution, global_flags, global.index())
    }
}
