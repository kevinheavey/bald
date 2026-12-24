use bald_binary_read::endian::{ByteOrder, Le};
use bald_binary_read::{read_u16_le as rd_u16, read_u32_le as rd_u32, read_u64_le as rd_u64};
use bald_elf_types::Arch;
use bald_input_types::SectionId;
/// Patch blob: header, section flags, sizes and hashes, incremental relocation
/// snapshots, symbol/FDE placements, copy jobs and RISC-V deletions. All tables
/// are 8-aligned; sizes are mutable and track the last committed input bodies.
pub const PATCH_BLOB_HEADER_LEN: usize = 112;
/// Optional immutable window-proof suffix, after all other tables and snapshots.
pub const PATCH_WINDOW_PROOFS: u8 = 4;
pub const PATCH_MODE_OFFSET: usize = 24;
/// Mode bit: the link took some of the object's sections as opaque (folded
/// or compressed sections), which its other inputs or layout decide. The
/// blob is then the link's own, and is not carried to another layout.
pub const PATCH_OPAQUE: u8 = 2;

/// Only these targets can safely consume patch blobs. Discriminants are wire tags.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
#[repr(u8)]
pub enum PatchArch {
    X86_64 = 1,
    Aarch64 = 2,
    Riscv64 = 3,
    X86 = 4,
    Ppc64 = 5,
    S390x = 6,
}

impl PatchArch {
    #[inline]
    #[expect(clippy::wildcard_enum_match_arm)]
    pub fn for_arch(arch: Arch) -> Option<Self> {
        Some(match arch {
            Arch::X86_64 => Self::X86_64,
            Arch::Aarch64 => Self::Aarch64,
            Arch::Riscv64 => Self::Riscv64,
            Arch::X86 => Self::X86,
            Arch::Ppc64 => Self::Ppc64,
            Arch::S390x => Self::S390x,
            _ => return None,
        })
    }

    fn from_tag(tag: u8) -> Option<Self> {
        Some(match tag {
            1 => Self::X86_64,
            2 => Self::Aarch64,
            3 => Self::Riscv64,
            4 => Self::X86,
            5 => Self::Ppc64,
            6 => Self::S390x,
            _ => return None,
        })
    }

    #[inline]
    pub fn arch(self) -> Arch {
        match self {
            Self::X86_64 => Arch::X86_64,
            Self::Aarch64 => Arch::Aarch64,
            Self::Riscv64 => Arch::Riscv64,
            Self::X86 => Arch::X86,
            Self::Ppc64 => Arch::Ppc64,
            Self::S390x => Arch::S390x,
        }
    }
}

/// The wire sentinel denotes a missing table. A present section at that
/// index or higher must decline caching, never masquerade as missing.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
#[repr(transparent)]
pub struct PatchSymtab(u16);

impl PatchSymtab {
    pub const ABSENT: Self = Self(u16::MAX);

    #[inline]
    pub fn for_section(section: Option<SectionId>) -> Option<Self> {
        let Some(section) = section else { return Some(Self::ABSENT) };
        (section.get() < u32::from(u16::MAX)).then_some(Self(section.get() as u16))
    }

    #[inline]
    pub fn section(self) -> Option<SectionId> {
        (self != Self::ABSENT).then_some(SectionId::from_u32(u32::from(self.0)))
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct PatchBlobHeader {
    pub section_count: usize,
    pub job_count: usize,
    pub shdr_hash: u64,
    pub strtab_hash: u64,
    pub incremental: bool,
    pub has_window_proofs: bool,
    pub has_dynsym: bool,
    pub arch: PatchArch,
    pub symtab_idx: PatchSymtab,
    pub symbol_size_count: usize,
    pub symtab_slot_count: usize,
    pub out_symtab_off: u64,
    pub dynsym_slot_count: usize,
    pub masked_symtab_hash: u64,
    pub eh_struct_hash: u64,
    pub eh_shndx: Option<SectionId>,
    pub fde_count: usize,
    pub out_dynsym_off: u64,
    pub aggregate_hash: u64,
    pub branch_hash: u64,
    /// The object's thread-local sections' types, sizes and alignments.
    pub tls_shape: u64,
    /// A hash of the object's loaded note sections.
    pub notes: u64,
}

impl PatchBlobHeader {
    pub fn decode(blob: &[u8]) -> Option<Self> {
        let header = blob.get(..PATCH_BLOB_HEADER_LEN)?;
        let mode = header[PATCH_MODE_OFFSET];
        if mode & !(1 | PATCH_OPAQUE | PATCH_WINDOW_PROOFS) != 0 {
            return None;
        }
        let flags = header[25];
        Some(Self {
            section_count: rd_u32(header, 0)? as usize,
            job_count: rd_u32(header, 4)? as usize,
            shdr_hash: rd_u64(header, 8)?,
            strtab_hash: rd_u64(header, 16)?,
            incremental: mode & 1 != 0,
            has_window_proofs: mode & PATCH_WINDOW_PROOFS != 0,
            has_dynsym: flags & 1 != 0,
            arch: PatchArch::from_tag(flags >> 1)?,
            symtab_idx: PatchSymtab(rd_u16(header, 26)?),
            symbol_size_count: rd_u32(header, 28)? as usize,
            symtab_slot_count: rd_u32(header, 32)? as usize,
            out_symtab_off: rd_u64(header, 36)?,
            dynsym_slot_count: rd_u32(header, 44)? as usize,
            masked_symtab_hash: rd_u64(header, 48)?,
            eh_struct_hash: rd_u64(header, 56)?,
            eh_shndx: match rd_u32(header, 64)? {
                u32::MAX => None,
                index => Some(SectionId::from_u32(index)),
            },
            fde_count: rd_u32(header, 68)? as usize,
            out_dynsym_off: rd_u64(header, 72)?,
            aggregate_hash: rd_u64(header, 80)?,
            branch_hash: rd_u64(header, 88)?,
            tls_shape: rd_u64(header, 96)?,
            notes: rd_u64(header, 104)?,
        })
    }

    pub fn encode(self) -> [u8; PATCH_BLOB_HEADER_LEN] {
        let mut bytes = [0u8; PATCH_BLOB_HEADER_LEN];
        bytes[PATCH_MODE_OFFSET] =
            self.incremental as u8 | if self.has_window_proofs { PATCH_WINDOW_PROOFS } else { 0 };
        bytes[25] = self.has_dynsym as u8 | (self.arch as u8) << 1;
        let eh_shndx = match self.eh_shndx {
            Some(section) => section.get(),
            None => u32::MAX,
        };
        let header = bytes.as_mut_slice();
        Le::put_at::<u32>(header, 0, self.section_count as u32);
        Le::put_at::<u32>(header, 4, self.job_count as u32);
        Le::put_at::<u64>(header, 8, self.shdr_hash);
        Le::put_at::<u64>(header, 16, self.strtab_hash);
        Le::put_at::<u16>(header, 26, self.symtab_idx.0);
        Le::put_at::<u32>(header, 28, self.symbol_size_count as u32);
        Le::put_at::<u32>(header, 32, self.symtab_slot_count as u32);
        Le::put_at::<u64>(header, 36, self.out_symtab_off);
        Le::put_at::<u32>(header, 44, self.dynsym_slot_count as u32);
        Le::put_at::<u64>(header, 48, self.masked_symtab_hash);
        Le::put_at::<u64>(header, 56, self.eh_struct_hash);
        Le::put_at::<u32>(header, 64, eh_shndx);
        Le::put_at::<u32>(header, 68, self.fde_count as u32);
        Le::put_at::<u64>(header, 72, self.out_dynsym_off);
        Le::put_at::<u64>(header, 80, self.aggregate_hash);
        Le::put_at::<u64>(header, 88, self.branch_hash);
        Le::put_at::<u64>(header, 96, self.tls_shape);
        Le::put_at::<u64>(header, 104, self.notes);
        bytes
    }
}

#[cfg(test)]
mod tests {
    use super::{Arch, PATCH_BLOB_HEADER_LEN, PatchArch, PatchBlobHeader, PatchSymtab, SectionId};

    #[test]
    fn patch_tags_preserve_wire_bytes() {
        let mut bytes = [0x35; PATCH_BLOB_HEADER_LEN];
        bytes[24] = 5;
        let targets = [Arch::X86_64, Arch::Aarch64, Arch::Riscv64, Arch::X86, Arch::Ppc64, Arch::S390x];
        for flags in 0..=u8::MAX {
            bytes[25] = flags;
            let Some(&arch) = (flags >> 1).checked_sub(1).and_then(|n| targets.get(usize::from(n))) else {
                assert!(PatchBlobHeader::decode(&bytes).is_none());
                continue;
            };
            let header = PatchBlobHeader::decode(&bytes).unwrap();
            assert_eq!(header.arch.arch(), arch);
            assert_eq!(Some(header.arch), PatchArch::for_arch(arch));
            assert_eq!(header.has_dynsym, flags & 1 != 0);
            assert_eq!(header.encode(), bytes);
        }
        assert!(PatchArch::for_arch(Arch::Arm).is_none());
    }

    #[test]
    fn absent_and_too_large_symtabs_are_distinct() {
        let mut bytes = [0; PATCH_BLOB_HEADER_LEN];
        bytes[25] = 2;
        for (index, wire) in [(None, u16::MAX), (Some(0), 0), (Some(65534), 65534)] {
            let section = index.map(SectionId::from_u32);
            bytes[26..28].copy_from_slice(&wire.to_le_bytes());
            let header = PatchBlobHeader::decode(&bytes).unwrap();
            assert_eq!(Some(header.symtab_idx), PatchSymtab::for_section(section));
            assert_eq!(header.symtab_idx.section(), section);
            assert_eq!(header.encode(), bytes);
        }
        for index in [65535, 65536, u32::MAX] {
            assert!(PatchSymtab::for_section(Some(SectionId::from_u32(index))).is_none());
        }
    }
}
