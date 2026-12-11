//! The unconditional jump edges that can redirect another section's calls.
use bald_elf_abi::Rela;
use bald_elf_types::{Arch, R_AARCH64_JUMP26, R_X86_64_PC32, R_X86_64_PLT32, SHF_EXECINSTR, SHF_WRITE};

/// Fold `bytes` into fingerprint `h`.
/// XXH3 keeps the ordered structural and relocation-window proofs
/// sensitive to paired high-bit edits. Multiply/xor word mixing let those
/// edits cancel exactly, even though the whole-file content hash differed.
#[inline]
pub fn mix_bytes(h: u64, bytes: &[u8]) -> u64 {
    (h.rotate_left(27) ^ twox_hash::XxHash3_64::oneshot(bytes)).wrapping_mul(0x0000_0100_0000_01B3)
}

/// Each jump is told by where it is, its type and addend, and its target:
/// a named symbol by its name and binding, for another object's symbol
/// can take a jump's symbol index from the one it had (`return g(x)`
/// edited to `return k(x)`); a local one by its section and value.
/// `symbols` is the object's `.symtab` and its string table.
pub fn extend(
    mut hash: u64,
    arch: Arch,
    section: usize,
    (flags, bytes, symbols): (u64, &[u8], (&[u8], &[u8])),
    relocations: impl Iterator<Item = Rela>,
) -> u64 {
    if !matches!(arch, Arch::X86_64 | Arch::Aarch64) || flags & (SHF_EXECINSTR | SHF_WRITE) != SHF_EXECINSTR {
        return hash;
    }
    for relocation in relocations {
        let at = usize::try_from(relocation.r_offset).ok();
        let jump = match (arch, relocation.rtype()) {
            (Arch::X86_64, R_X86_64_PC32 | R_X86_64_PLT32) => {
                at.and_then(|at| at.checked_sub(1)).is_some_and(|at| opcode(arch, bytes, at))
            }
            (Arch::Aarch64, R_AARCH64_JUMP26) => at.is_some_and(|at| opcode(arch, bytes, at)),
            _ => false,
        };
        if jump {
            hash = mix_bytes(
                hash,
                bytemuck::cast_slice(&[
                    section as u64,
                    relocation.r_offset,
                    relocation.r_info,
                    relocation.r_addend as u64,
                ]),
            );
            hash = target_identity(hash, symbols, relocation.sym() as usize);
        }
    }
    hash
}

fn target_identity(hash: u64, (symtab, strings): (&[u8], &[u8]), index: usize) -> u64 {
    let Some(entry) = index.checked_mul(24).and_then(|at| symtab.get(at..at.checked_add(24)?)) else {
        return mix_bytes(hash, &[0xff]);
    };
    let name = u32::from_le_bytes(entry[0..4].try_into().unwrap()) as usize;
    let name = strings.get(name..).map_or(&[][..], |tail| tail.split(|&byte| byte == 0).next().unwrap_or(tail));
    let hash = mix_bytes(mix_bytes(hash, name), &entry[4..5]);
    if entry[4] >> 4 == bald_elf_types::STB_LOCAL {
        // Section index and value.
        mix_bytes(mix_bytes(hash, &entry[6..8]), &entry[8..16])
    } else {
        hash
    }
}

/// Mirror has_jump_target's small-entry gate, including unrelocated jumps.
/// Symbol sizes and section sizes can change this gate while the edges remain
/// identical. Stop scanning symbols after the first qualifying entry.
pub fn target(
    view: bald_elf64_view::Elf64View<'_>,
    data: &[u8],
    arch: Arch,
    section: usize,
    symbol_type: u8,
    value: u64,
) -> Option<bool> {
    if section == 0 {
        return Some(false);
    }
    let Some(header) = view.section(section) else {
        return Some(false);
    };
    if header.flags() & (SHF_EXECINSTR | SHF_WRITE) != SHF_EXECINSTR
        || symbol_type == bald_elf_types::STT_SECTION && header.size() > 8
        || header.section_type() == bald_elf_types::SHT_NOBITS
    {
        return Some(false);
    }
    let bytes = data.get(header.file_range(data.len())?)?;
    let at = usize::try_from(value).ok()?;
    Some(opcode(arch, bytes, at))
}

// AArch64 instructions are little endian even for big-endian data targets.
fn opcode(arch: Arch, bytes: &[u8], at: usize) -> bool {
    if arch == Arch::Aarch64 {
        return bytes
            .get(at..at.saturating_add(4))
            .is_some_and(|b| u32::from_le_bytes(b.try_into().unwrap()) & 0xfc00_0000 == 0x1400_0000);
    }
    arch == Arch::X86_64 && bytes.get(at) == Some(&0xe9) && bytes.len().saturating_sub(at) >= 5
}

#[cfg(test)]
mod tests {
    use super::{Arch, opcode};
    #[test]
    fn gate_reads_complete_instructions_in_the_targets_instruction_order() {
        assert!(!opcode(Arch::X86_64, &[0xe9], 0));
        assert!(opcode(Arch::X86_64, &[0xe9, 0, 0, 0, 0], 0));
        assert!(opcode(Arch::Aarch64, &[0, 0, 0, 0x14], 0));
        assert!(!opcode(Arch::Aarch64, &[0x14, 0, 0, 0], 0));
    }
}
