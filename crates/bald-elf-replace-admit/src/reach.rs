//! Whether slots could take a target out of a reference's reach.

use bald_elf_types::{Arch, SHF_ALLOC, SHF_EXECINSTR};
use bald_input_types::FileRef;
use rayon::prelude::*;

/// Half the reach of a field that no thunk, stub or relaxation extends; the
/// rest is left for alignment, stubs and, but for branches, the data and the
/// GOT past the code. Numbers are the psABIs'.
fn reach(arch: Arch, kind: u32) -> Option<u64> {
    let bits = match arch {
        // CONDBR19; then TSTBR14, PREL16, ADR_PREL_LO21, LD_PREL_LO19,
        // GOT_LD_PREL19 and the TLSGD, TLSLD, TLSIE and TLSDESC forms; ABS16
        // and MOVW_UABS_G0, MOVW_SABS_G0 and MOVW_PREL_G0.
        Arch::Aarch64 | Arch::Aarch64Be => match kind {
            280 => 19,
            279 | 262 | 274 | 273 | 309 | 512 | 517 | 543 | 560 | 561 | 259 | 263 | 270 | 287 => 14,
            _ => return None,
        },
        // PC16; PC8.
        Arch::X86_64 | Arch::X32 => match kind {
            13 => 14,
            15 => 6,
            _ => return None,
        },
        Arch::X86 => match kind {
            21 => 14,
            23 => 6,
            _ => return None,
        },
        // BRANCH, JAL, RVC_BRANCH, RVC_JUMP.
        Arch::Riscv64 | Arch::Riscv32 | Arch::Riscv64Be | Arch::Riscv32Be => match kind {
            16 => 11,
            17 => 19,
            44 => 7,
            45 => 10,
            _ => return None,
        },
        // PC16; PC16DBL and PLT16DBL; the 12- and 24-bit pairs.
        Arch::S390x => match kind {
            16 => 14,
            17 | 18 => 15,
            62 | 63 => 11,
            64 | 65 => 23,
            _ => return None,
        },
        // REL14 and its two predictions, which LLD gives no thunk.
        Arch::Ppc32 => match kind {
            11..=13 => 14,
            _ => return None,
        },
        // B16; B21.
        Arch::LoongArch64 | Arch::LoongArch32 => match kind {
            64 => 16,
            65 => 21,
            _ => return None,
        },
        // DIR8WPN; IND12W.
        Arch::Sh4 | Arch::Sh4Be => match kind {
            3 => 7,
            4 => 11,
            _ => return None,
        },
        // PC16; PC8.
        Arch::M68k => match kind {
            5 => 14,
            6 => 6,
            _ => return None,
        },
        // WDISP22, WDISP16, WDISP19, WDISP10.
        Arch::Sparc64 => match kind {
            8 => 22,
            40 => 16,
            41 => 19,
            88 => 10,
            _ => return None,
        },
        // THM_JUMP11, THM_JUMP8.
        Arch::Arm | Arch::ArmBe => match kind {
            102 => 10,
            103 => 7,
            _ => return None,
        },
        Arch::Ppc64 | Arch::Ppc64Be | Arch::Ppc64V1 | Arch::Amdgpu => return None,
    };
    Some(1 << bits)
}

/// Whether code or data of `files` names something outside its own section
/// with a field that may no longer reach it once every section has its slot.
/// Compilers write none (but for AArch64's tiny model); assembly has short
/// branches to other sections and jump tables of 16-bit distances to code.
pub fn short_of_slots(par: &bald_par::Par, arch: Arch, files: &[FileRef<'_>]) -> bool {
    let code = |file: &FileRef<'_>| -> u64 {
        let slot = |section: usize| bald_incremental_slots::incremental_slot_of(file.section_geometry(section).0);
        (0..file.sections.len())
            .filter(|&section| file.sections[section].sh_flags & SHF_EXECINSTR != 0)
            .fold(0, |total: u64, section| total.saturating_add(slot(section)))
    };
    let code = par.iter(files).map(code).reduce(|| 0, u64::saturating_add);
    let strays = |file: &FileRef<'_>, section: usize| {
        // The scan reports a table that does not decode.
        file.relas_scratch(section).is_ok_and(|relas| {
            relas.iter().any(|rela| {
                reach(arch, rela.rtype()).is_some_and(|limit| code >= limit)
                    && file.sym_shndx(rela.sym() as usize) as usize != section
            })
        })
    };
    par.iter(files).any(|file| {
        (0..file.sections.len())
            .any(|section| file.sections[section].sh_flags & SHF_ALLOC != 0 && strays(file, section))
    })
}
