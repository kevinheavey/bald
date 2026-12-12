//! The relocated unconditional jumps of an ELF link's code, which branch
//! chaining reads: whether a file has a jump some other jump could reach,
//! and where its jumps are.
use anyhow::Result;
use bald_elf_types::{Arch, R_AARCH64_JUMP26, R_X86_64_PC32, R_X86_64_PLT32, SHF_EXECINSTR, SHF_WRITE, STT_SECTION};
use bald_input_types::{ObjectFile, SectionRelocationId};
use bald_layout_placement::Placement;

/// An unconditional jump instruction starts at `start`: x86-64 `jmp rel32`
/// or AArch64 `b` (little-endian on aarch64_be too).
#[expect(clippy::wildcard_enum_match_arm)]
fn jump_opcode(arch: Arch, bytes: &[u8], start: usize) -> bool {
    match arch {
        Arch::X86_64 => bytes.get(start) == Some(&0xe9) && start + 5 <= bytes.len(),
        Arch::Aarch64 | Arch::Aarch64Be => bytes
            .get(start..start.saturating_add(4))
            .and_then(|word| word.try_into().ok())
            .is_some_and(|word| u32::from_le_bytes(word) & 0xfc00_0000 == 0x1400_0000),
        _ => false,
    }
}
/// A relocated unconditional jump, judged from the relocation and the
/// instruction bytes alone. x86-64 relocates the displacement after the
/// one-byte opcode.
#[expect(clippy::wildcard_enum_match_arm)]
fn is_jump(arch: Arch, rtype: u32, offset: u64, bytes: &[u8]) -> bool {
    let Ok(off) = usize::try_from(offset) else {
        return false;
    };
    match arch {
        Arch::X86_64 => matches!(rtype, R_X86_64_PC32 | R_X86_64_PLT32) && off > 0 && jump_opcode(arch, bytes, off - 1),
        Arch::Aarch64 | Arch::Aarch64Be => rtype == R_AARCH64_JUMP26 && jump_opcode(arch, bytes, off),
        _ => false,
    }
}
/// Placed, non-writable executable sections: the only code chaining reads.
fn chained_section(obj: &ObjectFile, placements: &[Placement], si: usize) -> bool {
    obj.sections.get(si).is_some_and(|section| section.sh_flags & (SHF_EXECINSTR | SHF_WRITE) == SHF_EXECINSTR)
        && placements.get(si).is_some_and(|placement| placement.out_sec.output_section().is_some())
}
/// Whether some jump in this file could be the destination of another jump.
/// Jumps reach symbols (a section's start through its section symbol), so a
/// chain needs a jump exactly at a symbol's address; most links have none and
/// skip the relocation walk of `jump_sites`. A jump alone is a trampoline of
/// at most `TRAMPOLINE_MAX` bytes, so only symbols that small, or unsized
/// (assembly labels), have their first instruction read. Only an unnamed
/// mid-section jump target escapes this check.
pub fn has_jump_target(arch: Arch, obj: &ObjectFile, placements: &[Placement]) -> Result<bool> {
    const TRAMPOLINE_MAX: u64 = 8;
    if !matches!(arch, Arch::X86_64 | Arch::Aarch64 | Arch::Aarch64Be) {
        return Ok(false);
    }
    for (index, symbol) in obj.symbols.iter().enumerate() {
        if symbol.st_size > TRAMPOLINE_MAX {
            continue;
        }
        let Some(si) = obj.sym_real_section(index).map(|section| section.index()) else {
            continue;
        };
        if symbol.sym_type() == STT_SECTION
            && obj.sections.get(si).is_none_or(|section| section.sh_size > TRAMPOLINE_MAX)
        {
            continue;
        }
        let Ok(start) = usize::try_from(symbol.st_value) else {
            continue;
        };
        if chained_section(obj, placements, si) && jump_opcode(arch, obj.section_bytes(si)?, start) {
            return Ok(true);
        }
    }
    Ok(false)
}
/// Relocated jumps in one file's placed, non-writable executable sections,
/// for branch chaining. Nothing here depends on addresses, so layout finds
/// these while the pool is otherwise idle and chaining later reads only them.
pub fn jump_sites(arch: Arch, obj: &ObjectFile, placements: &[Placement]) -> Result<Vec<SectionRelocationId>> {
    let mut sites = Vec::new();
    if !matches!(arch, Arch::X86_64 | Arch::Aarch64 | Arch::Aarch64Be) {
        return Ok(sites);
    }
    for si in 0..obj.sections.len() {
        if !chained_section(obj, placements, si) {
            continue;
        }
        let bytes = obj.section_bytes(si)?;
        for (ri, rela) in obj.relas_for(si)?.iter().enumerate() {
            if is_jump(arch, rela.rtype(), rela.r_offset, bytes) {
                sites.push(SectionRelocationId::from_usize_unchecked(si, ri));
            }
        }
    }
    Ok(sites)
}
