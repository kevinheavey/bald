//! Whether inputs refer to functions other than by their entries, for the
//! incremental links that move a function and leave a jump in its place.

use bald_elf_reloc_names::interior::{interior, reads};
use bald_elf_types::{Arch, SHF_ALLOC, SHF_EXECINSTR, STT_FUNC};
use bald_input_types::FileRef;
use bald_resolve_types::{Definition, Resolution};

/// Whether an allocated section of `files` that is in the output, by its place, has such a reference to a global
/// function that an input defines. (A patch that brings another back looks at its references itself.)
pub fn referenced(
    par: &bald_par::Par,
    arch: Arch,
    files: &[FileRef<'_>],
    resolution: &Resolution<'_>,
    placed: &(dyn Fn(usize, usize) -> bool + Sync),
) -> bool {
    use rayon::iter::{IndexedParallelIterator, ParallelIterator};
    let function = |file: usize, symbol: u32| {
        let object = files[file];
        let Some(slot) = (symbol as usize).checked_sub(object.first_global) else { return false };
        let Some(&global) = resolution.file_globals[file].get(slot) else { return false };
        let Definition::Section(home) = resolution.globals[global.index()].def else { return false };
        files[home.file.index()].symbols.get(home.sym.index()).is_some_and(|symbol| symbol.sym_type() == STT_FUNC)
    };
    par.iter(files).enumerate().any(|(index, file)| {
        // Asked first of each relocation: most name a symbol of their own object, and the code is not read for those.
        let global = |symbol: u32| symbol as usize >= file.first_global;
        file.sections.iter().enumerate().any(|(section, header)| {
            let executable = header.sh_flags & SHF_EXECINSTR != 0;
            header.sh_flags & SHF_ALLOC != 0
                && placed(index, section)
                && file.relas_scratch(section).is_ok_and(|relas| {
                    let code = if executable { file.section_bytes(section).unwrap_or_default() } else { &[] };
                    relas.iter().enumerate().any(|(i, rela)| {
                        let following = || relas.iter().skip(i + 1).map(|rela| (rela.rtype(), rela.r_offset));
                        global(rela.sym())
                            && (interior(arch, executable, rela.rtype(), rela.r_addend)
                                || executable && reads(arch, code, (rela.rtype(), rela.r_offset), following()))
                            && function(index, rela.sym())
                    })
                })
        })
    })
}
