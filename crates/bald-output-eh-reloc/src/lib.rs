use bald_binary_write::{signed32, unsigned32};
use bald_eh_frame_runs::stores::Store;
use bald_elf_types::{
    Arch, R_386_32, R_386_PC32, R_386_PLT32, R_AARCH64_ABS32, R_AARCH64_ABS64, R_AARCH64_PREL32, R_AARCH64_PREL64,
    R_RISCV_32, R_RISCV_32_PCREL, R_RISCV_64, R_RISCV_ADD8, R_RISCV_ADD16, R_RISCV_ADD32, R_RISCV_ADD64, R_RISCV_SET6,
    R_RISCV_SET8, R_RISCV_SET16, R_RISCV_SET32, R_RISCV_SUB6, R_RISCV_SUB8, R_RISCV_SUB16, R_RISCV_SUB32,
    R_RISCV_SUB64, R_X86_64_16, R_X86_64_32, R_X86_64_32S, R_X86_64_64, R_X86_64_GOTPCREL, R_X86_64_PC16,
    R_X86_64_PC32, R_X86_64_PC64, R_X86_64_PLT32,
};

/// riscv in-place label-difference arithmetic used in `.eh_frame` CFI.
#[derive(Clone, Copy)]
pub enum RvKind {
    Add,
    Sub,
    Set,
    Set6,
    Sub6,
    /// LoongArch's low-6-bit add (DW_CFA_advance_loc deltas).
    Add6,
}

/// The relocations that appear in `.eh_frame`, classified by effect so the
/// per-arch type numbers collapse to one apply path.
// Without `repr`, the kinds would be spare values of `RvKind`, which takes longer to match.
#[derive(Clone, Copy)]
#[repr(u8)]
pub enum EhReloc {
    Abs64,
    Pc64,
    Pc32,
    Unsigned32,
    Abs32S,
    /// An absolute 32-bit field read either way, signed or unsigned.
    Abs32,
    Wrap32,
    /// x86-64's `R_X86_64_16`: a udata2/sdata2 pointer, checked as either.
    Abs16,
    /// A 32-bit PC-relative field taken modulo 2^32, on the 32-bit targets
    /// whose GNU ld and lld relocation checks no range.
    PcWrap32,
    /// riscv read-modify-write of `w` bytes (Set6/Sub6 use the low 6 bits of 1).
    Rv(RvKind, u8),
    /// x86-64 PC-relative two-byte field.
    Pc16,
}

/// Only value fields enter symbol resolution. GNU x86-64 GOTPCREL
/// addresses a plain GOT slot even when no symbol value is available.
#[derive(Clone, Copy)]
pub enum Field {
    Value(EhReloc),
    GotPc32,
}

const _: () = assert!(size_of::<Option<Field>>() == size_of::<Option<EhReloc>>());

impl Field {
    #[inline]
    pub fn absolute(self) -> bool {
        matches!(self, Self::Value(kind) if kind.absolute())
    }

    #[inline]
    pub fn width(self) -> usize {
        match self {
            Self::Value(kind) => kind.width(),
            Self::GotPc32 => 4,
        }
    }
}

impl EhReloc {
    /// An absolute address, which a PIC image would have to relocate.
    #[inline]
    pub fn absolute(self) -> bool {
        matches!(
            self,
            EhReloc::Abs64 | EhReloc::Unsigned32 | EhReloc::Abs32S | EhReloc::Abs32 | EhReloc::Wrap32 | EhReloc::Abs16
        )
    }

    #[inline]
    pub fn width(self) -> usize {
        match self {
            EhReloc::Abs64 | EhReloc::Pc64 => 8,
            EhReloc::Pc32
            | EhReloc::PcWrap32
            | EhReloc::Unsigned32
            | EhReloc::Abs32S
            | EhReloc::Abs32
            | EhReloc::Wrap32 => 4,
            EhReloc::Abs16 | EhReloc::Pc16 => 2,
            EhReloc::Rv(_, w) => w as usize,
        }
    }
}

impl EhReloc {
    /// What a field at address `place` holds for `symbol + addend`, in the low
    /// [`Self::width`] bytes, or `None` if that is out of range. `unsigned` is for a
    /// PC-relative field whose encoding is. `Rv` also needs what the field held.
    #[inline(always)]
    pub fn value(self, symbol: u64, addend: i64, place: u64, unsigned: bool) -> Option<u64> {
        let absolute = symbol.wrapping_add_signed(addend);
        let relative = absolute.wrapping_sub(place);
        match self {
            EhReloc::Abs64 => symbol.checked_add_signed(addend),
            EhReloc::Pc64 => Some(relative),
            EhReloc::Pc32 if unsigned => word(unsigned32(relative)),
            EhReloc::Pc32 => word(signed32(relative as i64)),
            EhReloc::Pc16 => {
                half(relative as i64, if unsigned { 0 } else { -0x8000 }, if unsigned { 0x1_0000 } else { 0x8000 })
            }
            EhReloc::PcWrap32 => Some(relative & 0xffff_ffff),
            EhReloc::Unsigned32 => match symbol.checked_add_signed(addend) {
                Some(value) => word(unsigned32(value)),
                None => None,
            },
            EhReloc::Abs32S => word(signed32(absolute as i64)),
            EhReloc::Abs32 => match signed32(absolute as i64) {
                Some(value) => Some(u64::from(value)),
                None => word(unsigned32(absolute)),
            },
            // i386 and RISC-V specify their absolute 32-bit relocation result
            // modulo the field width.
            EhReloc::Wrap32 => Some(absolute & 0xffff_ffff),
            EhReloc::Abs16 => half(absolute as i64, -0x8000, 0x1_0000),
            EhReloc::Rv(..) => None,
        }
    }
}

impl EhReloc {
    /// What this relocation puts at `at`, an offset of its record: [`Self::value`] in as many
    /// bytes as it is wide. `None` if that is out of range, and for `Rv`.
    // Naming each kind again lets the compiler choose once for both the value and the store.
    #[inline(always)]
    pub fn store(self, at: usize, symbol: u64, addend: i64, place: u64, unsigned: bool) -> Option<Store> {
        match self {
            EhReloc::Abs64 => Some(Store::Long(at, EhReloc::Abs64.value(symbol, addend, place, false)?)),
            EhReloc::Pc64 => Some(Store::Long(at, EhReloc::Pc64.value(symbol, addend, place, false)?)),
            EhReloc::Pc32 => Some(Store::Word(at, EhReloc::Pc32.value(symbol, addend, place, unsigned)? as u32)),
            EhReloc::Pc16 => Some(Store::Half(at, EhReloc::Pc16.value(symbol, addend, place, unsigned)? as u16)),
            EhReloc::Abs16 => Some(Store::Half(at, EhReloc::Abs16.value(symbol, addend, place, false)? as u16)),
            EhReloc::PcWrap32 | EhReloc::Unsigned32 | EhReloc::Abs32S | EhReloc::Abs32 | EhReloc::Wrap32 => {
                Some(Store::Word(at, self.value(symbol, addend, place, false)? as u32))
            }
            EhReloc::Rv(..) => None,
        }
    }
}

/// Where a field of `width` bytes is in its record, which has `len` bytes from `record` of the
/// input section on. `offset` is the field's in that section, before the record's end. `None` if the
/// field isn't all in the record.
#[inline(always)]
pub fn position(offset: u64, record: u64, width: usize, len: usize) -> Option<usize> {
    let at = offset.checked_sub(record)?;
    if at + width as u64 <= len as u64 { Some(at as usize) } else { None }
}

#[inline(always)]
fn word(value: Option<u32>) -> Option<u64> {
    Some(u64::from(value?))
}

#[inline(always)]
fn half(value: i64, minimum: i64, end: i64) -> Option<u64> {
    if minimum <= value && value < end { Some(value as u64 & 0xffff) } else { None }
}

/// The distance from an FDE's second word back to its CIE, which that word
/// holds. Both are addresses in the output.
#[inline(always)]
pub fn cie_pointer(fde: u64, cie: u64) -> Option<u32> {
    unsigned32(fde.checked_add(4)?.checked_sub(cie)?)
}

/// Map a target's `.eh_frame` relocation type to its effect. Returns `None` for
/// anything that should not appear there.
#[inline]
pub fn kind<const EXTENDED: bool>(arch: Arch, rt: u32, lld: bool) -> Option<Field> {
    Some(Field::Value(match arch {
        Arch::X86_64 | Arch::X32 => match rt {
            R_X86_64_64 => EhReloc::Abs64,
            R_X86_64_GOTPCREL if EXTENDED && !lld => return Some(Field::GotPc32),
            R_X86_64_PC16 if EXTENDED => EhReloc::Pc16,
            R_X86_64_PC64 => EhReloc::Pc64,
            R_X86_64_PC32 | R_X86_64_PLT32 => EhReloc::Pc32,
            R_X86_64_32 => EhReloc::Unsigned32,
            R_X86_64_32S => EhReloc::Abs32S,
            R_X86_64_16 => EhReloc::Abs16,
            _ => return None,
        },
        // i386's .eh_frame is PC-relative 32-bit throughout, and an absolute
        // pointer where the CIE says so.
        Arch::X86 => match rt {
            R_386_32 => EhReloc::Wrap32,
            R_386_PC32 | R_386_PLT32 => EhReloc::PcWrap32,
            _ => return None,
        },
        // SH-4, as mold: DIR32 and REL32 (addends were read out of place).
        Arch::Sh4 | Arch::Sh4Be => match rt {
            bald_elf_sh4::R_SH_DIR32 => EhReloc::Wrap32,
            bald_elf_sh4::R_SH_REL32 => EhReloc::PcWrap32,
            _ => return None,
        },
        // m68k, as mold: PC32 throughout, R_68K_32 for an absolute pointer.
        Arch::M68k => match rt {
            bald_elf_m68k::R_68K_32 => EhReloc::Wrap32,
            bald_elf_m68k::R_68K_PC32 => EhReloc::PcWrap32,
            _ => return None,
        },
        Arch::Arm | Arch::ArmBe => match rt {
            bald_elf_types::R_ARM_ABS32 => EhReloc::Wrap32,
            bald_elf_arm::R_ARM_REL32 => EhReloc::PcWrap32,
            _ => return None,
        },
        Arch::Aarch64 | Arch::Aarch64Be => match rt {
            R_AARCH64_ABS64 => EhReloc::Abs64,
            R_AARCH64_PREL64 => EhReloc::Pc64,
            R_AARCH64_PREL32 => EhReloc::Pc32,
            // [-2^31, 2^32), as the section writer and lld check it.
            R_AARCH64_ABS32 => EhReloc::Abs32,
            _ => return None,
        },
        Arch::Amdgpu => match rt {
            bald_elf_amdgpu::R_AMDGPU_ABS64 => EhReloc::Abs64,
            bald_elf_amdgpu::R_AMDGPU_ABS32 => EhReloc::Wrap32,
            bald_elf_amdgpu::R_AMDGPU_REL64 => EhReloc::Pc64,
            bald_elf_amdgpu::R_AMDGPU_REL32 => EhReloc::PcWrap32,
            _ => return None,
        },
        Arch::S390x => match rt {
            bald_elf_types::R_390_64 => EhReloc::Abs64,
            bald_elf_s390x::R_390_PC64 => EhReloc::Pc64,
            bald_elf_s390x::R_390_PC32 => EhReloc::Pc32,
            bald_elf_s390x::R_390_32 => EhReloc::Unsigned32,
            _ => return None,
        },
        // GCC's SPARC CFI is PC-relative 32-bit; the word forms come
        // aligned or not.
        Arch::Sparc64 => match bald_elf_sparc64::r_type(rt) {
            bald_elf_sparc64::R_SPARC_64 | bald_elf_sparc64::R_SPARC_UA64 => EhReloc::Abs64,
            bald_elf_sparc64::R_SPARC_DISP64 => EhReloc::Pc64,
            bald_elf_sparc64::R_SPARC_DISP32 => EhReloc::Pc32,
            bald_elf_sparc64::R_SPARC_32 | bald_elf_sparc64::R_SPARC_UA32 => EhReloc::Unsigned32,
            _ => return None,
        },
        Arch::Riscv64 | Arch::Riscv32 | Arch::Riscv64Be | Arch::Riscv32Be => match rt {
            R_RISCV_64 if !arch.is_32bit() => EhReloc::Abs64,
            R_RISCV_32 => EhReloc::Wrap32,
            R_RISCV_32_PCREL => EhReloc::Pc32,
            R_RISCV_ADD8 => EhReloc::Rv(RvKind::Add, 1),
            R_RISCV_SUB8 => EhReloc::Rv(RvKind::Sub, 1),
            R_RISCV_SET8 => EhReloc::Rv(RvKind::Set, 1),
            R_RISCV_SET6 => EhReloc::Rv(RvKind::Set6, 1),
            R_RISCV_SUB6 => EhReloc::Rv(RvKind::Sub6, 1),
            R_RISCV_ADD16 => EhReloc::Rv(RvKind::Add, 2),
            R_RISCV_SUB16 => EhReloc::Rv(RvKind::Sub, 2),
            R_RISCV_SET16 => EhReloc::Rv(RvKind::Set, 2),
            R_RISCV_ADD32 => EhReloc::Rv(RvKind::Add, 4),
            R_RISCV_SUB32 => EhReloc::Rv(RvKind::Sub, 4),
            R_RISCV_SET32 => EhReloc::Rv(RvKind::Set, 4),
            R_RISCV_ADD64 => EhReloc::Rv(RvKind::Add, 8),
            R_RISCV_SUB64 => EhReloc::Rv(RvKind::Sub, 8),
            _ => return None,
        },
        // LoongArch's CFI label differences are ADD/SUB pairs like riscv's,
        // which relaxation keeps honest by moving the labels.
        Arch::LoongArch64 | Arch::LoongArch32 => {
            use bald_elf_loongarch::{
                R_LARCH_32, R_LARCH_32_PCREL, R_LARCH_64, R_LARCH_64_PCREL, R_LARCH_ADD6, R_LARCH_ADD8, R_LARCH_ADD16,
                R_LARCH_ADD32, R_LARCH_ADD64, R_LARCH_SUB6, R_LARCH_SUB8, R_LARCH_SUB16, R_LARCH_SUB32, R_LARCH_SUB64,
            };
            match rt {
                R_LARCH_64 => EhReloc::Abs64,
                R_LARCH_32 => EhReloc::Wrap32,
                R_LARCH_32_PCREL => EhReloc::Pc32,
                R_LARCH_64_PCREL => EhReloc::Pc64,
                R_LARCH_ADD6 => EhReloc::Rv(RvKind::Add6, 1),
                R_LARCH_SUB6 => EhReloc::Rv(RvKind::Sub6, 1),
                R_LARCH_ADD8 => EhReloc::Rv(RvKind::Add, 1),
                R_LARCH_SUB8 => EhReloc::Rv(RvKind::Sub, 1),
                R_LARCH_ADD16 => EhReloc::Rv(RvKind::Add, 2),
                R_LARCH_SUB16 => EhReloc::Rv(RvKind::Sub, 2),
                R_LARCH_ADD32 => EhReloc::Rv(RvKind::Add, 4),
                R_LARCH_SUB32 => EhReloc::Rv(RvKind::Sub, 4),
                R_LARCH_ADD64 => EhReloc::Rv(RvKind::Add, 8),
                R_LARCH_SUB64 => EhReloc::Rv(RvKind::Sub, 8),
                _ => return None,
            }
        }
        Arch::Ppc64 | Arch::Ppc64Be | Arch::Ppc64V1 => match rt {
            bald_elf_ppc64_abi::R_PPC64_ADDR64 => EhReloc::Abs64,
            bald_elf_ppc64::R_PPC64_REL64 => EhReloc::Pc64,
            bald_elf_ppc64::R_PPC64_REL32 => EhReloc::Pc32,
            bald_elf_ppc64::R_PPC64_ADDR32 => EhReloc::Unsigned32,
            _ => return None,
        },
        Arch::Ppc32 => match rt {
            bald_elf_ppc32::R_PPC_ADDR32 => EhReloc::Wrap32,
            bald_elf_ppc32::R_PPC_REL32 => EhReloc::PcWrap32,
            _ => return None,
        },
    }))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn values_keep_the_low_bytes_of_their_field_and_refuse_the_rest() {
        let pc32 = |symbol, place, unsigned| EhReloc::Pc32.value(symbol, 0, place, unsigned);
        assert_eq!(pc32(0x1000, 0x2000, false), Some(0xffff_f000));
        assert_eq!(pc32(0x1000, 0x2000, true), None);
        assert_eq!(pc32(0x8000_0000, 0, false), None);
        assert_eq!(pc32(0x8000_0000, 0, true), Some(0x8000_0000));
        assert_eq!(EhReloc::PcWrap32.value(0x1000, 0, 0x2000, false), Some(0xffff_f000));
        assert_eq!(EhReloc::Pc64.value(0x1000, -8, 0x2000, false), Some(-0x1008i64 as u64));
        assert_eq!(EhReloc::Pc16.value(0, 0, 0x8000, false), Some(0x8000));
        assert_eq!(EhReloc::Pc16.value(0, 0, 0x8001, false), None);
        assert_eq!(EhReloc::Pc16.value(0xffff, 0, 0, true), Some(0xffff));
        assert_eq!(EhReloc::Abs64.value(1, -2, 0, false), None);
        assert_eq!(EhReloc::Unsigned32.value(u64::from(u32::MAX), 1, 0, false), None);
        assert_eq!(EhReloc::Unsigned32.value(0, -1, 0, false), None);
        assert_eq!(EhReloc::Abs32S.value(0, -1, 0, false), Some(0xffff_ffff));
        assert_eq!(EhReloc::Abs32.value(0xffff_ffff, 0, 0, false), Some(0xffff_ffff));
        assert_eq!(EhReloc::Abs32.value(0xffff_ffff, 1, 0, false), None);
        assert_eq!(EhReloc::Wrap32.value(0xffff_ffff, 1, 0, false), Some(0));
        assert_eq!(EhReloc::Abs16.value(0xffff, 0, 0, false), Some(0xffff));
        assert_eq!(EhReloc::Abs16.value(0xffff, 1, 0, false), None);
    }

    #[test]
    fn a_cie_pointer_counts_back_from_its_own_field() {
        assert_eq!(cie_pointer(0x118, 0x100), Some(0x1c));
        assert_eq!(cie_pointer(0x100, 0x118), None);
        assert_eq!(cie_pointer(1 << 32, 4), None);
        assert_eq!(cie_pointer(1 << 32, 5), Some(u32::MAX));
        assert_eq!(cie_pointer(u64::MAX, 0), None);
    }
    #[test]
    fn got_fields_require_the_extended_gnu_path() {
        let got = kind::<true>(Arch::X86_64, R_X86_64_GOTPCREL, false).unwrap();
        assert!(matches!(got, Field::GotPc32));
        assert_eq!(got.width(), 4);
        assert!(!got.absolute());
        assert!(kind::<true>(Arch::X86_64, R_X86_64_GOTPCREL, true).is_none());
        assert!(kind::<false>(Arch::X86_64, R_X86_64_GOTPCREL, false).is_none());
    }

    #[test]
    fn only_modulo_width_architectures_use_wrapping_abs32() {
        assert!(matches!(kind::<false>(Arch::X86, R_386_32, false), Some(Field::Value(EhReloc::Wrap32))));
        assert!(matches!(kind::<false>(Arch::Riscv64, R_RISCV_32, false), Some(Field::Value(EhReloc::Wrap32))));
        assert!(matches!(kind::<false>(Arch::X86_64, R_X86_64_32, false), Some(Field::Value(EhReloc::Unsigned32))));
        // AAELF64 checks ABS32 as -2^31 <= X < 2^32.
        assert!(matches!(kind::<false>(Arch::Aarch64, R_AARCH64_ABS32, false), Some(Field::Value(EhReloc::Abs32))));
    }
}
