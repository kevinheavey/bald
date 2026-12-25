/// Relocations for the address of a locally bound IFUNC, which its canonical
/// IPLT stub provides.
pub fn is_direct(machine: u16, kind: u32) -> bool {
    use bald_elf_types::EM_X86_64;
    if machine == bald_elf_types::EM_ARM {
        // Absolute, PC/base-relative, MOVW/MOVT and Thumb immediate addresses.
        // Calls and GOT loads alone retain the resolver's IFUNC identity.
        return matches!(kind, 2..=5 | 8 | 9 | 11 | 24 | 38 | 42..=50 | 53 | 54 | 57..=66 | 84..=89 | 132..=135);
    }
    if machine == bald_elf_types::EM_PPC64 {
        // Absolute and TOC/PC-relative addresses; branch and ordinary GOT
        // relocations alone do not make an ELFv2 IFUNC canonical.
        return matches!(kind, 1..=9 | 26 | 38..=42 | 44 | 47..=50 | 56 | 57 | 63 | 64 | 110 | 111 | 132 | 249..=252);
    }
    if machine == bald_elf_types::EM_PPC {
        // ADDR32/24/16*, REL32, UADDR32/16 and REL16*; not branches.
        return matches!(kind, 1..=6 | 24..=26 | 249..=252);
    }
    if machine == bald_elf_types::EM_386 {
        return matches!(
            kind,
            bald_elf_types::R_386_32
                | bald_elf_types::R_386_PC32
                | bald_elf_types::R_386_GOTOFF
                | bald_elf_types::R_386_PC16
                | bald_elf_types::R_386_PC8
        );
    }
    if machine == bald_elf_types::EM_RISCV {
        const R_RISCV_RVC_LUI: u32 = 46;
        return matches!(
            kind,
            bald_elf_types::R_RISCV_HI20
                | R_RISCV_RVC_LUI
                | bald_elf_types::R_RISCV_LO12_I
                | bald_elf_types::R_RISCV_LO12_S
                | bald_elf_types::R_RISCV_PCREL_HI20
                | bald_elf_types::R_RISCV_32_PCREL
                | bald_elf_types::R_RISCV_32
                | bald_elf_types::R_RISCV_64
        );
    }
    if machine == bald_elf_types::EM_SPARCV9 {
        // 32-bit words, DISP*, PC10/PC22 and their 64-bit pieces, and GOT-relative
        // addresses; not branches, or loads of a GOT slot.
        return matches!(kind, 3..=6 | 16 | 17 | 23 | 37..=39 | 46 | 80 | 81);
    }
    if machine == bald_elf_types::EM_AARCH64 {
        // Direct ABS/PREL, ADR, MOVW and low-address fields; CALL26/JUMP26
        // alone keep the resolver's IFUNC symbol.
        return matches!(kind, 257..=280 | 284..=293 | 299);
    }
    machine == EM_X86_64 && x86_64_direct(kind)
}

/// Whether a type is a field with the address of its symbol, or a distance to it.
#[inline(always)]
fn x86_64_direct(kind: u32) -> bool {
    use bald_elf_types::{
        R_X86_64_8, R_X86_64_16, R_X86_64_32, R_X86_64_32S, R_X86_64_64, R_X86_64_GOTOFF64, R_X86_64_PC8,
        R_X86_64_PC16, R_X86_64_PC32, R_X86_64_PC64,
    };
    matches!(
        kind,
        R_X86_64_64
            | R_X86_64_PC32
            | R_X86_64_PC64
            | R_X86_64_GOTOFF64
            | R_X86_64_32
            | R_X86_64_32S
            | R_X86_64_16
            | R_X86_64_8
            | R_X86_64_PC16
            | R_X86_64_PC8
    )
}

/// `Reference::needs_stub` for x86-64. `writable` is asked only for a full-width word.
#[inline(always)]
pub fn x86_64_needs_stub(kind: u32, lld: bool, pic: bool, writable: impl FnOnce() -> bool) -> bool {
    use bald_elf_types::{R_X86_64_64, R_X86_64_PLT32};
    if lld || pic {
        return x86_64_direct(kind);
    }
    // GNU's fixed executable resolves writable full-width words in place, and
    // publishes an actually called IFUNC at its canonical PLT. Read-only or
    // narrow addresses need a canonical stub.
    if kind == R_X86_64_64 { !writable() } else { kind == R_X86_64_PLT32 || x86_64_direct(kind) }
}

/// Which RISC-V references make a GNU-mode IFUNC's stub its canonical
/// address: `lui` halves and PC-relative addresses, which can name nothing
/// else and which data words and GOT entries must then share (GNU ld
/// PR 34256), and position-dependent words.
pub fn gnu_riscv_canonical(pic: bool, kind: u32) -> bool {
    use bald_elf_types::{R_RISCV_32, R_RISCV_32_PCREL, R_RISCV_64, R_RISCV_HI20, R_RISCV_PCREL_HI20};
    const R_RISCV_RVC_LUI: u32 = 46;
    matches!(kind, R_RISCV_HI20 | R_RISCV_RVC_LUI | R_RISCV_PCREL_HI20 | R_RISCV_32_PCREL)
        || !pic && matches!(kind, R_RISCV_32 | R_RISCV_64)
}

/// Whether GNU ld resolves an absolute PIC word of a pointer's size, with no
/// explicit addend, in place: `preemptible` is the symbol's, and `zero`
/// whether the word itself holds no addend.
pub fn gnu_direct_word(
    machine: u16,
    abi: u32,
    preemptible: impl FnOnce() -> bool,
    zero: impl FnOnce() -> bool,
) -> bool {
    use bald_elf_types::{EM_386, EM_ARM, EM_PPC, EM_PPC64, EM_RISCV, EM_X86_64};
    match machine {
        EM_X86_64 | EM_RISCV => true,
        EM_PPC64 => abi == 2,
        EM_PPC => preemptible(),
        EM_386 | EM_ARM => zero(),
        _ => false,
    }
}

/// A reference to an IFUNC from an allocated section, on targets other than x86-64.
pub struct Reference {
    pub machine: u16,
    /// The low two bits of `e_flags`, which name the ELF ABI on ppc64.
    pub abi: u32,
    pub kind: u32,
    pub lld: bool,
    pub pic: bool,
    /// The field is an absolute word of a pointer's size.
    pub absolute: bool,
}
impl Reference {
    /// Whether the IFUNC needs a canonical stub, whose address this reference gets.
    pub fn needs_stub(&self) -> bool {
        use bald_elf_types::{EM_AARCH64, EM_ARM, EM_PPC, EM_PPC64, EM_RISCV, EM_SPARCV9};
        const R_PPC64_GOT_PCREL34: u32 = 133;
        let &Self { machine, abi, kind, lld, pic, absolute } = self;
        // An address that code computes in a PIC image can only be the stub.
        // GNU's full-width words there take the resolver's answer otherwise.
        let code = pic && !absolute;
        let direct = is_direct(machine, kind)
            && match machine {
                EM_ARM => lld || code,
                EM_AARCH64 => lld || !pic || code,
                EM_PPC | EM_SPARCV9 => !lld && code,
                EM_PPC64 if abi == 2 => lld || code,
                EM_PPC64 => !pic && !absolute,
                _ => true,
            };
        // LLD's ELFv2 PC-relative GOT loads publish the stub, including the
        // matching data word. ELFv1 TOC references and words share one descriptor.
        let ppc64 = machine == EM_PPC64
            && if abi == 2 { lld && kind == R_PPC64_GOT_PCREL34 } else { matches!(kind, 47..=50 | 63 | 64) };
        (direct || ppc64) && (lld || machine != EM_RISCV || gnu_riscv_canonical(pic, kind))
    }
}
