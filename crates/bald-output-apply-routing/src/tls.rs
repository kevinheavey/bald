//! Thread-local values that GNU ld and lld write differently from an
//! ordinary S + A: tombstoned DTP-relative fields, and lld's TLS-segment
//! offsets for absolute references.
use bald_elf_types::R_X86_64_16;
use bald_elf_types::{
    Arch, R_386_32, R_386_TLS_LDO_32, R_390_64, R_AARCH64_ABS32, R_AARCH64_ABS64, R_ARM_ABS32, R_RISCV_TLS_DTPREL32,
    R_RISCV_TLS_DTPREL64, R_X86_64_32, R_X86_64_32S, R_X86_64_64, R_X86_64_DTPOFF32, R_X86_64_DTPOFF64,
};
use bald_input_types::symbol_flags::{DISCARDED, TLS};
use bald_output_apply_types::RelocationLayout;
use bald_resolve_types::Definition;
use std::num::NonZeroU32;
/// No module contributes storage for an unresolved weak TLS symbol. Its
/// DTP-relative value is zero even when another symbol creates a TLS segment.
#[inline]
pub fn weak_dtp_base(
    obj: &bald_input_types::ObjectFile<'_>,
    resolution: &bald_resolve_types::Resolution<'_>,
    file: bald_input_types::FileId,
    sym: usize,
    base: i64,
) -> i64 {
    if sym >= obj.first_global {
        let global = resolution.file_globals[file.index()][sym - obj.first_global];
        if absent_weak(resolution.globals[global.index()].def) {
            return 0;
        }
    }
    base
}
#[inline]
fn absent_weak(definition: Definition) -> bool {
    if let Definition::Dynamic { source, weak, .. } = definition {
        return weak && source.dso().is_none();
    }
    matches!(definition, Definition::WeakUndef)
}
/// Word/dword DTP-relative relocation types for a module's TLS offsets.
#[inline]
fn dtp_types(arch: Arch) -> (u32, u32) {
    match arch {
        Arch::X86_64 | Arch::X32 => (R_X86_64_DTPOFF32, R_X86_64_DTPOFF64),
        Arch::X86 => (R_386_TLS_LDO_32, 0),
        Arch::Arm | Arch::ArmBe => (bald_elf_arm::R_ARM_TLS_LDO32, 0),
        Arch::Riscv64 | Arch::Riscv32 | Arch::Riscv64Be | Arch::Riscv32Be => {
            (R_RISCV_TLS_DTPREL32, R_RISCV_TLS_DTPREL64)
        }
        Arch::LoongArch64 | Arch::LoongArch32 => {
            (bald_elf_loongarch::R_LARCH_TLS_DTPREL32, bald_elf_loongarch::R_LARCH_TLS_DTPREL64)
        }
        Arch::S390x => (bald_elf_s390x::R_390_TLS_LDO32, bald_elf_s390x::R_390_TLS_LDO64),
        Arch::Ppc32 => (bald_elf_ppc32::R_PPC_DTPREL32, 0),
        Arch::Ppc64 | Arch::Ppc64V1 | Arch::Ppc64Be => (0, bald_elf_ppc64::R_PPC64_DTPREL64),
        Arch::Sparc64 => (bald_elf_sparc64::R_SPARC_TLS_DTPOFF32, bald_elf_sparc64::R_SPARC_TLS_DTPOFF64),
        Arch::Sh4 | Arch::Sh4Be => (bald_elf_sh4::R_SH_TLS_DTPOFF32, 0),
        Arch::M68k => (bald_elf_m68k::R_68K_TLS_LDO32, 0),
        Arch::Aarch64 | Arch::Aarch64Be | Arch::Amdgpu => (0, 0),
    }
}
/// Architecture-dependent DTP relocation facts, prepared once per section.
pub struct DtpRelocations {
    word: Option<NonZeroU32>,
    dword: Option<NonZeroU32>,
    big_endian: bool,
}

impl DtpRelocations {
    #[inline]
    pub fn new(arch: Arch) -> Self {
        let (word, dword) = dtp_types(arch);
        Self { word: NonZeroU32::new(word), dword: NonZeroU32::new(dword), big_endian: arch.big_endian() }
    }

    #[inline(always)]
    pub fn write_tombstone(&self, rtype: u32, dst: &mut [u8], offset: usize, value: i64) -> bool {
        let width = match NonZeroU32::new(rtype) {
            Some(kind) if self.word == Some(kind) => DtpWidth::Word,
            Some(kind) if self.dword == Some(kind) => DtpWidth::DoubleWord,
            _ => return false,
        };
        write_dtp_tombstone(self.big_endian, dst, offset, width, value)
    }
}

enum DtpWidth {
    Word = 4,
    DoubleWord = 8,
}

#[cold]
#[inline(never)]
fn write_dtp_tombstone(big_endian: bool, dst: &mut [u8], offset: usize, width: DtpWidth, value: i64) -> bool {
    let width = width as usize;
    let Some(field) = dst.get_mut(offset..offset.saturating_add(width)) else {
        return false;
    };
    if big_endian {
        field.copy_from_slice(&(value as u64).to_be_bytes()[8 - width..]);
    } else {
        field.copy_from_slice(&(value as u64).to_le_bytes()[..width]);
    }
    true
}

/// What a DTP-relative field subtracts from S + A, given the symbol's
/// `symbol_flags`: the module's DTP `base`, or for a discarded variable,
/// whose S + A is the tombstone, nothing in GNU mode (ld writes the
/// tombstone as is) and in lld mode the `bias` lld's own relocate step
/// subtracts after it (ppc's 0x8000).
#[inline]
pub fn dtp_base<const BIAS: i64>(layout: &RelocationLayout<'_, '_>, flags: u8, base: i64) -> i64 {
    if flags & DISCARDED == 0 {
        base
    } else if layout.lld {
        BIAS
    } else {
        0
    }
}

/// What an absolute relocation subtracts from a symbol's address. lld
/// (`getSymVA`) takes a TLS symbol's value as its offset in the TLS
/// segment, which clang's DWARF locations (`DW_OP_const8u` with an
/// absolute relocation, then `DW_OP_GNU_push_tls_address`) rely on; GNU ld
/// writes the address. Allocated TLS-offset words likewise do not slide
/// with the image and are excluded from the dynamic relocation plan.
#[inline]
pub fn tls_base(layout: &RelocationLayout<'_, '_>, _unallocated: bool, flags: u8) -> u64 {
    if layout.lld && flags & (TLS | DISCARDED) == TLS { layout.tls_vaddr } else { 0 }
}

/// Whether `rtype` is one of the absolute address relocations of the
/// architectures the generic applier serves.
#[expect(clippy::wildcard_enum_match_arm)]
pub fn absolute(arch: Arch, rtype: u32) -> bool {
    match arch {
        Arch::X86_64 | Arch::X32 => {
            matches!(rtype, R_X86_64_64 | R_X86_64_32 | R_X86_64_32S | bald_elf_types::R_X86_64_8 | R_X86_64_16)
        }
        Arch::X86 => rtype == R_386_32,
        Arch::Aarch64 | Arch::Aarch64Be => matches!(rtype, R_AARCH64_ABS64 | R_AARCH64_ABS32),
        Arch::Arm | Arch::ArmBe => rtype == R_ARM_ABS32,
        Arch::S390x => matches!(rtype, R_390_64 | bald_elf_s390x::R_390_32),
        Arch::Sh4 | Arch::Sh4Be => rtype == bald_elf_sh4::R_SH_DIR32,
        Arch::M68k => rtype == bald_elf_m68k::R_68K_32,
        Arch::Amdgpu => matches!(rtype, bald_elf_amdgpu::R_AMDGPU_ABS32 | bald_elf_amdgpu::R_AMDGPU_ABS64),
        _ => false,
    }
}

#[cfg(test)]
mod tests {
    use super::{DtpRelocations, absolute};
    use bald_elf_types::{Arch, R_390_64, R_X86_64_64, R_X86_64_DTPOFF32, R_X86_64_DTPOFF64};

    #[test]
    fn dtp_tombstone_is_written_verbatim() {
        let x64 = DtpRelocations::new(Arch::X86_64);
        let mut dst = [0xaa; 12];
        assert!(x64.write_tombstone(R_X86_64_DTPOFF64, &mut dst, 0, 0));
        assert!(x64.write_tombstone(R_X86_64_DTPOFF32, &mut dst, 8, 1));
        assert_eq!(dst, [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0]);
        assert!(!x64.write_tombstone(R_X86_64_64, &mut dst, 0, 0));
        let mut be = [0xaa; 8];
        let ldo64 = bald_elf_s390x::R_390_TLS_LDO64;
        assert!(DtpRelocations::new(Arch::S390x).write_tombstone(ldo64, &mut be, 0, 1));
        for kind in [0, u32::MAX] {
            assert!(!DtpRelocations::new(Arch::X86).write_tombstone(kind, &mut be, 0, 0));
        }
        assert_eq!(be, [0, 0, 0, 0, 0, 0, 0, 1]);
        let mut short = [0xaa; 4];
        assert!(!x64.write_tombstone(R_X86_64_DTPOFF64, &mut short, 0, 0));
    }

    #[test]
    fn absolute_types() {
        assert!(absolute(Arch::X86_64, R_X86_64_64));
        assert!(!absolute(Arch::X86_64, R_X86_64_DTPOFF64));
        assert!(absolute(Arch::S390x, R_390_64));
        assert!(!absolute(Arch::Riscv64, R_X86_64_64));
    }
}
