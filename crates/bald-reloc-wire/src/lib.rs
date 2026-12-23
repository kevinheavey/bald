//! Relocation tables a transcoded image keeps in their input's own form.
//!
//! bald's parser reads 64-bit little-endian RELA records. A 32-bit or
//! big-endian input's tables were all widened or byte-swapped into that form
//! when the input was transcoded: an ARM debug link's 96 MB of REL records
//! became 288 MB written into fresh memory, and s390x's 281 MB of RELA was
//! swapped into a copy, though nearly all of it belongs to debug sections,
//! which only the writer reads, once, while it applies them.
//!
//! A table for a section the loader never maps now stays as the input wrote
//! it, and is decoded when it is applied (`bald_input_relocations::lazy`).
//! Its header keeps a relocation type with an entry size no widened table
//! has, which names its form (`Wire::header`, `Wire::of`).
//!
//! `widen32` is the one rule for a 32-bit record's 64-bit form, used both
//! by the transcoder for the tables it still widens and here.

pub mod implicit;

use anyhow::{Result, bail};
use bald_binary_read::endian::{Be, ByteOrder, Order};
use bald_elf_abi::Rela;
use bald_elf_types::{EM_ARM, EM_SH, SHT_REL, SHT_RELA};

/// The form of a table a transcoded image keeps as its input wrote it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Wire {
    /// ELF32 REL: the addend is in the relocated bytes.
    Rel32 { big: bool },
    /// ELF32 RELA (SH-4's addends are in the relocated bytes too).
    Rela32 { big: bool },
    /// Big-endian ELF64 RELA.
    Rela64Big,
}

impl Wire {
    pub const fn entry_size(self) -> usize {
        match self {
            Self::Rel32 { .. } => 8,
            Self::Rela32 { .. } => 12,
            Self::Rela64Big => 24,
        }
    }

    /// The section type and entry size that mark this form in an image.
    /// A widened table is RELA with 24-byte entries, and a native ELF64 REL
    /// has 16-byte ones, so none of these is ambiguous.
    pub const fn header(self) -> (u32, u64) {
        match self {
            Self::Rel32 { .. } => (SHT_REL, 8),
            Self::Rela32 { .. } => (SHT_RELA, 12),
            Self::Rela64Big => (SHT_REL, 24),
        }
    }

    /// The form a header marks, in an image widened from ELF32 (`elf32`)
    /// or transcoded from big-endian (`big`).
    pub const fn of(sh_type: u32, entsize: u64, elf32: bool, big: bool) -> Option<Self> {
        match (sh_type, entsize, elf32) {
            (SHT_REL, 8, true) => Some(Self::Rel32 { big }),
            (SHT_RELA, 12, true) => Some(Self::Rela32 { big }),
            (SHT_REL, 24, false) if big => Some(Self::Rela64Big),
            _ => None,
        }
    }

    /// The number of records in a table of `len` bytes, if whole.
    pub const fn count(self, len: usize) -> Option<usize> {
        let size = self.entry_size();
        if len.is_multiple_of(size) { Some(len / size) } else { None }
    }
}

/// One ELF32 REL (`rel`) or RELA record of `machine`, as bald's 64-bit
/// RELA. `target` is the relocated section's bytes: REL keeps its addend
/// there, in the target's order and instruction encoding (big-endian REL is
/// armeb's), and so does SH-4's RELA for the types that carry one, whose
/// record addend is zero (like mold, it is ignored). A relocation pointing
/// outside its section reads an addend of zero; the parser rejects it in
/// its own terms.
#[inline]
pub fn widen32<const BE: bool>(machine: u16, rel: bool, entry: &[u8], target: &[u8]) -> Rela {
    let word = |at: usize| entry.get(at..at + 4).map_or(0, Order::<BE>::get32);
    let (r_offset, info) = (word(0), word(4));
    let (sym, rtype) = (info >> 8, info & 0xff);
    let at = r_offset as usize;
    let addend = if machine == EM_SH {
        if bald_elf_sh4::addend_in_place(rtype) {
            target.get(at..at.saturating_add(4)).map_or(0, |b| i64::from(Order::<BE>::get32(b) as i32))
        } else if !rel && !bald_elf_sh4::addend_in_field(rtype) {
            // Unlike SH's word relocations, a relaxable branch carries its
            // target offset in the RELA addend, and a marker its operand.
            i64::from(word(8) as i32)
        } else {
            0
        }
    } else if !rel {
        i64::from(word(8) as i32)
    } else if machine == EM_ARM {
        // ARM's addend is often an instruction immediate.
        bald_elf_arm::rel_addend::<BE>(rtype, target, at)
    } else {
        match bald_elf_i386::i386_rel_addend_width(rtype) {
            Some(1) => target.get(at).map_or(0, |&b| i64::from(b as i8)),
            Some(2) => bald_binary_read::read_i16_le(target, at).map_or(0, i64::from),
            Some(4) => bald_binary_read::read_i32_le(target, at).map_or(0, i64::from),
            _ => 0,
        }
    };
    Rela { r_offset: u64::from(r_offset), r_info: (u64::from(sym) << 32) | u64::from(rtype), r_addend: addend }
}

/// One big-endian ELF64 RELA record, as bald's little-endian one.
#[inline]
pub fn swap64(entry: &[u8]) -> Rela {
    let at = |offset: usize| entry.get(offset..offset + 8).map_or(0, Be::get64);
    Rela { r_offset: at(0), r_info: at(8), r_addend: at(16) as i64 }
}

/// Whether an image was widened from ELF32 and transcoded from big-endian,
/// as its identification bytes say.
pub fn image_kind(image: &[u8]) -> (bool, bool) {
    (
        image.get(bald_elf_types::EI_WIDENED_ELF32) == Some(&bald_elf_types::ELFCLASS32),
        image.get(bald_elf_types::EI_TRANSCODED_MSB) == Some(&bald_elf_types::ELFDATA2MSB),
    )
}

/// The input form a relocation section's header marks in an image of
/// `kind` (`image_kind`); `None` for every table of any other image.
pub fn form((elf32, big): (bool, bool), sh_type: u32, entsize: u64) -> Option<Wire> {
    if elf32 || big { Wire::of(sh_type, entsize, elf32, big) } else { None }
}

/// A whole table's records, or `None` if it is malformed.
pub fn decode(wire: Wire, machine: u16, table: &[u8], target: &[u8]) -> Option<Vec<Rela>> {
    let mut out = Vec::new();
    decode_into(wire, machine, table, target, &mut out).ok()?;
    Some(out)
}

/// Decode a table of form `wire` and `machine` for the section whose bytes
/// are `target`, appending its records to `out`.
pub fn decode_into(wire: Wire, machine: u16, table: &[u8], target: &[u8], out: &mut Vec<Rela>) -> Result<()> {
    let Some(count) = wire.count(table.len()) else {
        bail!("relocation table is not a whole number of {}-byte entries", wire.entry_size());
    };
    out.reserve(count);
    let entries = table.chunks_exact(wire.entry_size());
    match wire {
        Wire::Rel32 { big: true } => out.extend(entries.map(|e| widen32::<true>(machine, true, e, target))),
        Wire::Rel32 { big: false } => out.extend(entries.map(|e| widen32::<false>(machine, true, e, target))),
        Wire::Rela32 { big: true } => out.extend(entries.map(|e| widen32::<true>(machine, false, e, target))),
        Wire::Rela32 { big: false } => out.extend(entries.map(|e| widen32::<false>(machine, false, e, target))),
        Wire::Rela64Big => out.extend(entries.map(swap64)),
    }
    Ok(())
}

#[cfg(test)]
mod tests;
