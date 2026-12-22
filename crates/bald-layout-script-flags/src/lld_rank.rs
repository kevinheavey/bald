//! LLD's output section ranks, compared by proximity to place orphans.
use bald_elf_types::{SHF_ALLOC, SHF_EXECINSTR, SHF_TLS, SHF_WRITE, SHT_NOBITS, SHT_NOTE, SHT_PROGBITS};
use bald_script_sections::Sections;

/// Keeps an orphan `.got.plt` behind the inputs of its rank, which LLD adds first.
pub const GOT_PLT: u32 = 1 << 5;

/// LLD's permission, TLS, RELRO and NOBITS rank bits. The large-section bit
/// has meaning on x86-64; other supported ELF targets do not use it here.
/// Under `-z norelro` no section ranks as RELRO; under `-z now` `.got.plt`
/// does.
pub fn rank(
    name: &[u8],
    sh_type: u32,
    arch: bald_elf_types::Arch,
    script: &Sections,
    addressed: bool,
    flags: u64,
) -> u32 {
    let z = script.z;
    let nobits = sh_type == SHT_NOBITS;
    let mut rank = if addressed { 0 } else { 1 << 27 };
    if flags & SHF_ALLOC == 0 {
        return rank | (1 << 26);
    }
    let write = flags & SHF_WRITE != 0;
    let executable = flags & SHF_EXECINSTR != 0;
    let large = flags & 0x1000_0000 != 0;
    if !write && !executable {
        if !large {
            rank |= 1 << 9;
        }
        rank |= if name == b".interp" {
            1
        } else if sh_type == SHT_NOTE {
            2
        } else if sh_type != SHT_PROGBITS {
            3
        } else {
            1 << 11
        };
    } else if executable {
        rank |= match (large, write) {
            (true, true) => 1 << 16,
            (true, false) => 1 << 10,
            (false, true) => 1 << 13,
            (false, false) => 1 << 12,
        };
    } else {
        rank |= 1 << 14;
        if flags & SHF_TLS == 0 {
            rank |= 1 << 7;
        }
        let relro = !z.norelro
            && (flags & SHF_TLS != 0
                || matches!(
                    sh_type,
                    bald_elf_types::SHT_INIT_ARRAY | bald_elf_types::SHT_FINI_ARRAY | bald_elf_types::SHT_PREINIT_ARRAY
                )
                // LLD places PPC32 .got2 with ordinary data. Ranking it before
                // .data can move it ahead of the script's page alignment.
                || !script.lld && name == b".got2"
                || z.now && name == b".got.plt"
                || matches!(
                    name,
                    b".dynamic"
                        | b".got"
                        | b".toc"
                        | b".ctors"
                        | b".dtors"
                        | b".jcr"
                        | b".eh_frame"
                        | b".fini_array"
                        | b".init_array"
                        | b".preinit_array"
                        | b".data.rel.ro"
                        | b".bss.rel.ro"
                ));
        if !relro {
            rank |= 1 << 8;
        }
        if arch.is_ppc64() && name == b".toc" {
            rank |= 1 << 4;
        } else if arch.is_ppc64() && name == b".got" {
            rank |= 1 << 3;
        } else if name == b".got.plt" {
            rank |= GOT_PLT;
        }
        if large {
            rank |= 1 << 9;
        }
    }
    if nobits {
        rank |= 1 << 6;
    }
    // Keep RISC-V small data at the data/BSS boundary, within reach of gp.
    if arch.is_riscv() && (name == b".sdata" || nobits && name != b".sbss") {
        rank |= 1;
    }
    rank
}
