//! Whether inputs refer to functions other than by their entries, for the
//! incremental links that move a function and leave a jump in its place.

use bald_elf_reloc_names::interior::{interior, reads};
use bald_elf_types::{Arch, SHF_ALLOC, SHF_EXECINSTR, STT_FUNC};
use bald_input_types::FileRef;
use bald_resolve_types::{Definition, Resolution};

/// Whether an allocated section of `files` has such a reference to a global
/// function that an input defines.
pub fn referenced(par: &bald_par::Par, arch: Arch, files: &[FileRef<'_>], resolution: &Resolution<'_>) -> bool {
    use rayon::iter::{IndexedParallelIterator, ParallelIterator};
    let function = |file: usize, symbol: u32| {
        let object = files[file];
        let Some(slot) = (symbol as usize).checked_sub(object.first_global) else { return false };
        let Some(&global) = resolution.file_globals[file].get(slot) else { return false };
        let Definition::Section(home) = resolution.globals[global.index()].def else { return false };
        files[home.file.index()].symbols.get(home.sym.index()).is_some_and(|symbol| symbol.sym_type() == STT_FUNC)
    };
    par.iter(files).enumerate().any(|(index, file)| {
        file.sections.iter().enumerate().any(|(section, header)| {
            let executable = header.sh_flags & SHF_EXECINSTR != 0;
            header.sh_flags & SHF_ALLOC != 0
                && file.relas_scratch(section).is_ok_and(|relas| {
                    let code = if executable { file.section_bytes(section).unwrap_or_default() } else { &[] };
                    relas.iter().enumerate().any(|(i, rela)| {
                        let following = || relas.iter().skip(i + 1).map(|rela| (rela.rtype(), rela.r_offset));
                        (interior(arch, executable, rela.rtype(), rela.r_addend)
                            || executable && reads(arch, code, (rela.rtype(), rela.r_offset), following()))
                            && function(index, rela.sym())
                    })
                })
        })
    })
}
