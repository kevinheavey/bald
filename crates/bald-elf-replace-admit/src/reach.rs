//! Whether slots could take AArch64 targets out of a reference's reach.

use bald_elf_types::{
    R_AARCH64_ABS16, R_AARCH64_ADR_PREL_LO21, R_AARCH64_CONDBR19, R_AARCH64_GOT_LD_PREL19, R_AARCH64_LD_PREL_LO19,
    R_AARCH64_MOVW_PREL_G0, R_AARCH64_MOVW_SABS_G0, R_AARCH64_MOVW_UABS_G0, R_AARCH64_PREL16,
    R_AARCH64_TLSGD_ADR_PREL21, R_AARCH64_TLSIE_LD_GOTTPREL_PREL19, R_AARCH64_TLSLD_ADR_PREL21, R_AARCH64_TSTBR14,
    SHF_ALLOC, SHF_EXECINSTR,
};
use bald_input_types::FileRef;
use rayon::prelude::*;

/// `R_AARCH64_TLSDESC_LD_PREL19` and `R_AARCH64_TLSDESC_ADR_PREL21`.
const TLSDESC_SHORT: std::ops::RangeInclusive<u32> = 560..=561;

/// Whether code or data of `files` names something outside its own section with a
/// field that may no longer reach it once every section has its slot. No
/// veneer extends these. The compiler's own code has none outside the tiny
/// model; assembly branches to other sections with `tbz` and `cbz`, and has
/// jump tables of 16-bit distances to code.
pub fn short_of_slots(par: &bald_par::Par, files: &[FileRef<'_>]) -> bool {
    let code = |file: &FileRef<'_>| -> u64 {
        let slot = |section: usize| bald_incremental_slots::incremental_slot_of(file.section_geometry(section).0);
        (0..file.sections.len())
            .filter(|&section| file.sections[section].sh_flags & SHF_EXECINSTR != 0)
            .fold(0, |total: u64, section| total.saturating_add(slot(section)))
    };
    let code = par.iter(files).map(code).reduce(|| 0, u64::saturating_add);
    // Half of each reach is left for alignment, stubs and, but for branches,
    // the data and the GOT past the code.
    if code < 1 << 14 {
        return false;
    }
    let strays = |file: &FileRef<'_>, section: usize| {
        // The scan reports a table that does not decode.
        file.relas_scratch(section).is_ok_and(|relas| {
            relas.iter().any(|rela| {
                let limit = match rela.rtype() {
                    R_AARCH64_CONDBR19 => 1 << 19,
                    R_AARCH64_TSTBR14
                    | R_AARCH64_PREL16
                    | R_AARCH64_MOVW_PREL_G0
                    | R_AARCH64_ABS16
                    | R_AARCH64_MOVW_UABS_G0
                    | R_AARCH64_MOVW_SABS_G0
                    | R_AARCH64_ADR_PREL_LO21
                    | R_AARCH64_LD_PREL_LO19
                    | R_AARCH64_GOT_LD_PREL19
                    | R_AARCH64_TLSIE_LD_GOTTPREL_PREL19
                    | R_AARCH64_TLSGD_ADR_PREL21
                    | R_AARCH64_TLSLD_ADR_PREL21 => 1 << 14,
                    kind if TLSDESC_SHORT.contains(&kind) => 1 << 14,
                    _ => return false,
                };
                code >= limit && file.sym_shndx(rela.sym() as usize) as usize != section
            })
        })
    };
    par.iter(files).any(|file| {
        (0..file.sections.len())
            .any(|section| file.sections[section].sh_flags & SHF_ALLOC != 0 && strays(file, section))
    })
}
