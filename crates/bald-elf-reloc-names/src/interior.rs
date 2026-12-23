//! Which relocations need more of a function than its entry.

use bald_elf_types::{
    Arch, R_AARCH64_LDST8_ABS_LO12_NC, R_AARCH64_LDST16_ABS_LO12_NC, R_AARCH64_LDST32_ABS_LO12_NC,
    R_AARCH64_LDST64_ABS_LO12_NC, R_AARCH64_LDST128_ABS_LO12_NC, R_RISCV_LO12_I, R_RISCV_PCREL_HI20,
    R_RISCV_PCREL_LO12_I, R_X86_64_32, R_X86_64_32S, R_X86_64_64, R_X86_64_PC32, R_X86_64_PLT32,
};

/// Whether a relocation against a function, in code if `executable`, may
/// name a place past the function's entry or read its bytes. A jump left
/// where the function was serves neither. A PC-relative data word with an
/// addend may also be the distance to a label; it counts.
pub fn interior(arch: Arch, executable: bool, kind: u32, addend: i64) -> bool {
    if arch == Arch::X86_64 && executable {
        return match kind {
            // The field ends an instruction, or an immediate of up to four bytes does.
            R_X86_64_PC32 | R_X86_64_PLT32 => !(-8..=-4).contains(&addend),
            R_X86_64_64 | R_X86_64_32 | R_X86_64_32S => addend != 0,
            // The addends of the GOT forms are the field's distance too.
            _ => false,
        };
    }
    let load = matches!(
        kind,
        R_AARCH64_LDST8_ABS_LO12_NC
            | R_AARCH64_LDST16_ABS_LO12_NC
            | R_AARCH64_LDST32_ABS_LO12_NC
            | R_AARCH64_LDST64_ABS_LO12_NC
            | R_AARCH64_LDST128_ABS_LO12_NC
    );
    addend != 0 || arch == Arch::Aarch64 && load
}

/// Whether the instruction in `code` that a relocation, given by its kind
/// and offset, is of reads memory at the address and does not merely take
/// it: at a function's entry, these are bytes of the function. `following`
/// holds the relocations after it. (AArch64's loads have kinds of their own.)
pub fn reads(arch: Arch, code: &[u8], (kind, offset): (u32, u64), following: impl Iterator<Item = (u32, u64)>) -> bool {
    let before = |distance: u64| code.get(usize::try_from(offset.checked_sub(distance)?).ok()?).copied();
    let word = |at: u64| {
        let bytes = code.get(usize::try_from(at).ok()?..)?.first_chunk::<4>()?;
        Some(u32::from_le_bytes(*bytes))
    };
    // LOAD and LOAD-FP.
    let loads = |instruction: u32| matches!(instruction & 0x7f, 0x03 | 0x07);
    const LEA: Option<u8> = Some(0x8d);
    match (arch, kind) {
        // A RIP-relative operand. No branch ends in such a byte.
        (Arch::X86_64, R_X86_64_PC32) => before(1).is_some_and(|modrm| modrm & 0xc7 == 0x05) && before(2) != LEA,
        // An absolute one has an index byte with neither base nor index.
        (Arch::X86_64, R_X86_64_32 | R_X86_64_32S) => {
            before(1) == Some(0x25) && before(2).is_some_and(|modrm| modrm & 0xc7 == 0x04) && before(3) != LEA
        }
        (Arch::Riscv64, R_RISCV_LO12_I) => word(offset).is_some_and(loads),
        // The low half names the instruction with the high one, not the function.
        (Arch::Riscv64, R_RISCV_PCREL_HI20) => word(offset).is_some_and(|high| {
            let low = |(kind, at)| (kind == R_RISCV_PCREL_LO12_I).then(|| word(at)).flatten();
            let through = |low: &u32| low >> 15 & 31 == high >> 7 & 31;
            following.take(16).filter_map(low).filter(through).any(loads)
        }),
        _ => false,
    }
}

#[test]
fn loads_are_told_from_addresses() {
    let reads = |arch, code: &[u8], kind, offset| reads(arch, code, (kind, offset), std::iter::empty());
    for (code, kind, expected) in [
        (&[0x8b, 0x3d][..], R_X86_64_PC32, true),
        (&[0x0f, 0xb6, 0x05], R_X86_64_PC32, true),
        (&[0x48, 0x8d, 0x05], R_X86_64_PC32, false),
        (&[0xe8], R_X86_64_PC32, false),
        (&[0x0f, 0x85], R_X86_64_PC32, false),
        (&[0x8b, 0x04, 0x25], R_X86_64_32S, true),
        (&[0x48, 0x8d, 0x04, 0x25], R_X86_64_32S, false),
        (&[0xbe], R_X86_64_32, false),
    ] {
        let offset = code.len() as u64;
        assert_eq!(reads(Arch::X86_64, &[code, &[0; 4]].concat(), kind, offset), expected, "{code:x?}");
    }
    // lbu a0, 0(a5) and addi a5, a5, 0, each after auipc a5, 0.
    for (low, expected) in [(0x0007_c503_u32, true), (0x0007_8793, false)] {
        assert_eq!(reads(Arch::Riscv64, &low.to_le_bytes(), R_RISCV_LO12_I, 0), expected);
        let code = [0x0000_0797_u32.to_le_bytes(), low.to_le_bytes()].concat();
        let following = [(R_RISCV_PCREL_LO12_I, 4)].into_iter();
        assert_eq!(super::interior::reads(Arch::Riscv64, &code, (R_RISCV_PCREL_HI20, 0), following), expected);
    }
}

#[test]
fn entry_references_are_told_from_interior_ones() {
    for (arch, executable, kind, addend, expected) in [
        (Arch::X86_64, true, R_X86_64_PLT32, -4, false),
        (Arch::X86_64, true, R_X86_64_PC32, 0, true),
        (Arch::X86_64, false, R_X86_64_PC32, 0, false),
        (Arch::X86_64, true, bald_elf_types::R_X86_64_GOTPCREL, -4, false),
        (Arch::X86_64, false, R_X86_64_64, 5, true),
        (Arch::Aarch64, true, bald_elf_types::R_AARCH64_CALL26, 0, false),
        (Arch::Aarch64, true, bald_elf_types::R_AARCH64_CALL26, 4, true),
        (Arch::Aarch64, true, R_AARCH64_LDST32_ABS_LO12_NC, 0, true),
    ] {
        assert_eq!(interior(arch, executable, kind, addend), expected, "{arch:?} {kind} {addend}");
    }
}
