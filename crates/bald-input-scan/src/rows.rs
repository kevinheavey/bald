//! The rows that an archive scan computes for the global symbols of an ELF64 member.
use anyhow::{Result, bail};
use bald_elf_types::{
    SHF_GROUP, SHN_COMMON, SHN_LORESERVE, SHN_UNDEF, SHN_XINDEX, STB_GLOBAL, STB_WEAK, STT_FUNC, STT_GNU_IFUNC,
};
use bald_elf64_view::Elf64View;
use bald_input_name::{NameHashKeys, c_str_hash2};
use bald_input_storage::LinkStorage;
use bald_input_types::{GsymMeta, LazyKind};

/// What the rows of one member have in common.
#[derive(Clone, Copy)]
pub(crate) struct Rows<'a, 'data> {
    pub storage: &'a LinkStorage,
    pub name: &'a str,
    pub view: Elf64View<'data>,
    pub keys: &'a NameHashKeys,
    pub strtab: &'data [u8],
    /// The section indices of definitions in section 0xff00 or later.
    pub extended: &'data [u8],
    pub first_global: usize,
}

/// What the scan learns from the names and bindings of all rows.
pub(crate) struct Seen {
    /// A global's name holds `@` (a symbol version). Local names never need versions.
    pub holds_at: bool,
    pub plain: bool,
}

impl Rows<'_, '_> {
    /// Fill one slot for each symbol record.
    #[inline(always)]
    pub fn fill(self, records: &[[u8; 24]], slots: &mut [GsymMeta]) -> Result<Seen> {
        assert!(records.len() == slots.len(), "a row for each archive symbol");
        let mut seen = Seen { holds_at: false, plain: true };
        // Rule out versions with a single scan of the table. Cap the work at
        // 256 bytes per global so a few globals never pull in a huge table
        // of local or section names. Only a referenced name counts.
        let check_versions = self.strtab.len() / 256 >= records.len() || memchr::memchr(b'@', self.strtab).is_some();
        for index in 0..records.len() {
            let (row, names) = self.row(index, &records[index], check_versions)?;
            seen = Seen { holds_at: seen.holds_at | names.holds_at, plain: seen.plain & names.plain };
            slots[index] = row;
        }
        Ok(seen)
    }

    #[inline(always)]
    fn row(self, index: usize, record: &[u8; 24], check_versions: bool) -> Result<(GsymMeta, Seen)> {
        let st_name = u32::from_le_bytes([record[0], record[1], record[2], record[3]]);
        if st_name as usize >= self.strtab.len() {
            bail!(
                "{}: global symbol {} name offset {st_name} is outside its string table",
                self.name,
                self.first_global + index
            );
        }
        let (st_info, st_other) = (record[4], record[5]);
        let st_shndx = u16::from_le_bytes([record[6], record[7]]);
        // Find the NUL and build both hashes in the summary's first walk.
        // Resolution and any later full parse consume these exact bits.
        // A table hit may belong to a local name, so check the global itself.
        let (name, h, c) = c_str_hash2(self.keys, self.strtab, st_name);
        let kind = self.kind(st_info, st_shndx);
        let seen = Seen {
            holds_at: check_versions && memchr::memchr(b'@', name).is_some(),
            plain: st_info.wrapping_sub(STB_GLOBAL << 4) <= 2 && !matches!(kind, LazyKind::Common),
        };
        let flags = self.flags(index, st_info, st_other, st_shndx);
        Ok((GsymMeta { len: name.len() as u32, flags, h, c }.with_kind(kind), seen))
    }

    #[inline(always)]
    fn flags(self, index: usize, st_info: u8, st_other: u8, st_shndx: u16) -> u32 {
        // Local visibility also prevents a shared definition from
        // displacing a tentative definition in a selected member.
        let local = if st_other & 3 != 0 { GsymMeta::LOCAL_REFERENCE } else { 0 };
        let mut flags = local | GsymMeta::replace_flags(u32::from(st_shndx), st_info, st_other);
        let ty = st_info & 15;
        if ty == STT_FUNC || ty == STT_GNU_IFUNC || ((0xff00..=0xff1f).contains(&st_shndx) && st_shndx != 0xff02) {
            flags |= GsymMeta::NON_DATA_DEFINITION;
            if ty == STT_GNU_IFUNC && st_shndx != SHN_UNDEF {
                self.storage.note_ifunc_definition();
            }
        }
        if ty == 13 && self.view.machine() == bald_elf_types::EM_SPARCV9 {
            flags |= GsymMeta::REGISTER_REFERENCE;
        }
        if st_info >> 4 == STB_WEAK && st_shndx != SHN_UNDEF && self.grouped(index, st_shndx) {
            flags |= GsymMeta::GROUPED_DEFINITION;
        }
        flags
    }

    /// Whether the section of a definition belongs to a group.
    #[inline(always)]
    fn grouped(self, index: usize, st_shndx: u16) -> bool {
        let section = match st_shndx {
            SHN_XINDEX => {
                let at = (self.first_global + index) * 4;
                let word = self.extended.get(at..at + 4).and_then(|b| b.try_into().ok());
                word.map_or(usize::MAX, |b| u32::from_le_bytes(b) as usize)
            }
            index if index >= SHN_LORESERVE => usize::MAX,
            index => usize::from(index),
        };
        self.view.section(section).is_some_and(|section| section.flags() & SHF_GROUP != 0)
    }

    #[inline(always)]
    fn kind(self, st_info: u8, st_shndx: u16) -> LazyKind {
        let weak = st_info >> 4 == STB_WEAK;
        if st_shndx == SHN_UNDEF {
            return if weak { LazyKind::WeakUndef } else { LazyKind::StrongUndef };
        }
        if st_shndx == SHN_COMMON || st_shndx == 0xff02 && self.view.machine() == bald_elf_types::EM_X86_64 {
            return LazyKind::Common;
        }
        if weak { LazyKind::Def } else { LazyKind::StrongDef }
    }
}
