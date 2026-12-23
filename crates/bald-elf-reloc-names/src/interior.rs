//! Which relocations need more of a function than its entry.

use bald_elf_types::{
    Arch, R_AARCH64_LDST8_ABS_LO12_NC, R_AARCH64_LDST16_ABS_LO12_NC, R_AARCH64_LDST32_ABS_LO12_NC,
    R_AARCH64_LDST64_ABS_LO12_NC, R_AARCH64_LDST128_ABS_LO12_NC, R_X86_64_32, R_X86_64_32S, R_X86_64_64, R_X86_64_PC32,
    R_X86_64_PLT32,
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
