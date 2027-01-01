//! The parts of a PE image the linker made rather than took from an input,
//! as lld-link records them in the PDB: one section contribution of the
//! `* Linker *` module per piece lld-link makes a chunk of. The tables a
//! data directory names are read back from the image itself, so a full link
//! and a patch that moved one describe it alike: the import and delay-import
//! tables entry by entry, the export table, each base-relocation block, the
//! debug directory and the data it names, and the load configuration's
//! guard tables. Code the linker writes (import and delay-load thunks)
//! callers add from their own plans.

use bald_binary_read::endian::{ByteOrder, Le};
use bald_failure::Failure;
use std::borrow::Cow;

use bald_pdb_model::{CoffGroup, Contribution};

/// Random access to an image's file bytes.
pub trait Bytes {
    fn bytes(&self, at: usize, len: usize) -> Option<Cow<'_, [u8]>>;
}

impl Bytes for &[u8] {
    fn bytes(&self, at: usize, len: usize) -> Option<Cow<'_, [u8]>> {
        self.get(at..at.checked_add(len)?).map(Cow::Borrowed)
    }
}

/// A synthetic partial section's intrinsic identity, independent of the output
/// section it is merged into. Contributions still use the output's flags.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Group {
    Common,
    ImportDirectory,
    ImportLookup,
    ImportAddress,
    ImportHintName,
    ImportDllName,
}

impl Group {
    pub fn member(self, section: u16, offset: u32, size: u32) -> Member<'static> {
        let name: &[u8] = match self {
            Self::Common => b".bss",
            Self::ImportDirectory => b".idata$2",
            Self::ImportLookup => b".idata$4",
            Self::ImportAddress => b".idata$5",
            Self::ImportHintName => b".idata$6",
            Self::ImportDllName => b".idata$7",
        };
        let characteristics = if self == Self::Common { 0xc000_0080 } else { 0x4000_0040 };
        (section, name, characteristics, offset, size)
    }
}

/// One linker-made piece: its RVA, size, and the `S_COFFGROUP` lld-link
/// gives it, if any (the import table's `.idata$N`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Chunk {
    pub rva: u64,
    pub size: u64,
    pub group: Option<Group>,
}

impl Chunk {
    pub fn new(rva: u64, size: u64) -> Chunk {
        Chunk { rva, size, group: None }
    }
}

struct Header {
    rva: u64,
    span: u64,
    raw_off: u64,
    raw_size: u64,
    characteristics: u32,
}

/// An image's section table and data directories, over its bytes.
pub struct Image<'a> {
    bytes: &'a dyn Bytes,
    sections: Vec<Header>,
    /// Whether each section starts no lower than the one before it.
    ascending: bool,
    image_base: u64,
    pe32plus: bool,
    directories: Vec<(u32, u32)>,
}

/// The data directories whose tables are linker-made: export, import, base
/// relocation, debug, load configuration (its guard tables) and delay
/// import.
pub const TABLES: [usize; 6] = [0, 1, 5, 6, 10, 13];

/// More entries than any real table has: a malformed one stops here.
const LIMIT: usize = 1 << 24;

fn u16_of<const AT: usize>(bytes: &[u8]) -> u16 {
    u16::from_le_bytes([bytes[AT], bytes[AT + 1]])
}

fn u32_of(bytes: &[u8], at: usize) -> u32 {
    Le::get_at::<u32>(bytes, at)
}

enum LookupTable {
    Import,
    // Without a separate lookup table the address entries also supply the names.
    Address { read_names: bool },
    DelayImport,
}

impl<'a> Image<'a> {
    pub fn parse(bytes: &'a dyn Bytes) -> Option<Image<'a>> {
        let pe = u32_of(&bytes.bytes(0x3c, 4)?, 0) as usize;
        let head = bytes.bytes(pe, 24)?;
        if &head[..4] != b"PE\0\0" {
            return None;
        }
        let count = usize::from(u16_of::<6>(&head));
        let optional_size = usize::from(u16_of::<20>(&head));
        let optional = bytes.bytes(pe + 24, optional_size)?;
        let pe32plus = u16_of::<0>(&optional) == 0x20b;
        let (base, dirs_at) = if pe32plus {
            (Le::read::<u64>(&optional, 24)?, 112)
        } else {
            (u64::from(u32_of(optional.get(28..32)?, 0)), 96)
        };
        let dir_count = (u32_of(optional.get(dirs_at - 4..dirs_at)?, 0) as usize).min(16);
        let directories = (0..dir_count)
            .map(|i| {
                let at = dirs_at + i * 8;
                Some((u32_of(optional.get(at..at + 4)?, 0), u32_of(optional.get(at + 4..at + 8)?, 0)))
            })
            .collect::<Option<Vec<_>>>()?;
        let table = bytes.bytes(pe + 24 + optional_size, count * 40)?;
        let sections: Vec<Header> = table
            .as_chunks::<40>()
            .0
            .iter()
            .map(|h| {
                let (virtual_size, rva) = (u32_of(h, 8), u32_of(h, 12));
                let (raw_size, raw_off) = (u32_of(h, 16), u32_of(h, 20));
                Header {
                    rva: u64::from(rva),
                    span: u64::from(virtual_size.max(raw_size)),
                    raw_off: u64::from(raw_off),
                    raw_size: u64::from(raw_size),
                    characteristics: u32_of(h, 36),
                }
            })
            .collect();
        let ascending = sections.is_sorted_by_key(|header| header.rva);
        Some(Image { bytes, sections, ascending, image_base: base, pe32plus, directories })
    }

    /// The sections up to the last that may hold `rva`.
    fn up_to(&self, rva: u64) -> &[Header] {
        let end = if self.ascending { self.sections.partition_point(|h| h.rva <= rva) } else { self.sections.len() };
        &self.sections[..end]
    }

    /// The section holding `rva`: its number, the offset in it, and its
    /// characteristics. With `/align` below `/filealign`, one section's raw
    /// padding reaches over the next's addresses: the later one holds them.
    pub fn place(&self, rva: u64) -> Option<(u16, u32, u32)> {
        let (index, header) =
            self.up_to(rva).iter().enumerate().rev().find(|(_, h)| h.rva <= rva && rva < h.rva + h.span.max(1))?;
        Some((u16::try_from(index + 1).ok()?, u32::try_from(rva - header.rva).ok()?, header.characteristics))
    }

    /// The address of `offset` in section `number`, as `place` gives them.
    pub fn address(&self, number: u16, offset: u32) -> Option<u64> {
        Some(self.sections.get(usize::from(number).checked_sub(1)?)?.rva + u64::from(offset))
    }

    pub fn read(&self, rva: u64, len: usize) -> Option<Cow<'_, [u8]>> {
        let header = self.up_to(rva).iter().rev().find(|h| h.rva <= rva && rva < h.rva + h.raw_size)?;
        let offset = rva - header.rva;
        if offset + len as u64 > header.raw_size {
            return None;
        }
        self.bytes.bytes(usize::try_from(header.raw_off + offset).ok()?, len)
    }

    fn u32(&self, rva: u64) -> Option<u32> {
        Some(u32_of(&self.read(rva, 4)?, 0))
    }

    fn word(&self, rva: u64) -> Option<u64> {
        if self.pe32plus {
            Some(u64::from_le_bytes(self.read(rva, 8)?[..].try_into().ok()?))
        } else {
            self.u32(rva).map(u64::from)
        }
    }

    fn word_size(&self) -> u64 {
        if self.pe32plus { 8 } else { 4 }
    }

    /// The length of the NUL-terminated string at `rva`, with its NUL.
    fn string(&self, rva: u64) -> Option<u64> {
        let mut len = 0u64;
        loop {
            let step = 64usize;
            let piece = self.read(rva + len, step).or_else(|| (1..step).rev().find_map(|n| self.read(rva + len, n)))?;
            if let Some(at) = piece.iter().position(|&b| b == 0) {
                return Some(len + at as u64 + 1);
            }
            len += piece.len() as u64;
            if len > 0x10000 {
                return None;
            }
        }
    }

    fn directory(&self, index: usize) -> Option<(u64, u64)> {
        let &(rva, size) = self.directories.get(index)?;
        (rva != 0 && size != 0).then_some((u64::from(rva), u64::from(size)))
    }

    /// Every linker-made table piece the data directories reach.
    pub fn chunks(&self) -> Vec<Chunk> {
        let mut out: Vec<Chunk> = TABLES.iter().flat_map(|&directory| self.table_chunks(directory)).collect();
        out.sort_unstable();
        out.dedup();
        out
    }

    /// The pieces of the table data directory `directory` (one of
    /// `TABLES`) reaches.
    pub fn table_chunks(&self, directory: usize) -> Vec<Chunk> {
        let mut out = Vec::new();
        // A malformed table still gives the pieces before the fault.
        let _ = match directory {
            0 => self.exports(&mut out),
            1 => self.imports(&mut out),
            5 => self.base_relocations(&mut out),
            6 => self.debug(&mut out),
            10 => self.guard_tables(&mut out),
            13 => self.delay_imports(&mut out),
            _ => Err(Failure::Malformed),
        };
        out
    }

    /// What decides the pieces of the table data directory `directory`
    /// reaches, short of reading it all: its directory entry, and the bytes
    /// of a table read whole (the debug directory, the base relocations and
    /// the load configuration). Tables a patch cannot change in place (the
    /// import, delay-import and export tables, which it replaces or links
    /// in full for) count by their entries alone.
    pub fn table_identity(&self, directory: usize) -> Option<Vec<u8>> {
        let (rva, size) = self.directory(directory).unwrap_or((0, 0));
        let mut out = [rva.to_le_bytes(), size.to_le_bytes()].concat();
        let whole = match directory {
            5 | 6 => size,
            10 => u64::from(self.u32(rva)?),
            _ => 0,
        };
        if whole != 0 {
            out.extend_from_slice(&self.read(rva, usize::try_from(whole).ok()?)?);
        }
        Some(out)
    }

    fn exports(&self, out: &mut Vec<Chunk>) -> Result<(), Failure> {
        let (rva, size) = self.directory(0).ok_or(Failure::Malformed)?;
        let directory = self.read(rva, 40).ok_or(Failure::Malformed)?;
        out.push(Chunk::new(rva, 40));
        let functions = u64::from(u32_of(&directory, 20));
        let names = u64::from(u32_of(&directory, 24));
        let (addresses, name_table, ordinals) =
            (u64::from(u32_of(&directory, 28)), u64::from(u32_of(&directory, 32)), u64::from(u32_of(&directory, 36)));
        let name = u64::from(u32_of(&directory, 12));
        if name != 0 {
            out.push(Chunk::new(name, self.string(name).ok_or(Failure::Malformed)?));
        }
        if functions != 0 && addresses != 0 {
            out.push(Chunk::new(addresses, functions * 4));
            // Forwarders: entries naming a string in the export table.
            for i in 0..functions.min(LIMIT as u64) {
                let target = u64::from(self.u32(addresses + i * 4).ok_or(Failure::Malformed)?);
                if (rva..rva + size).contains(&target) {
                    out.push(Chunk::new(target, self.string(target).ok_or(Failure::Malformed)?));
                }
            }
        }
        if names != 0 && name_table != 0 {
            out.push(Chunk::new(name_table, names * 4));
            for i in 0..names.min(LIMIT as u64) {
                let name = u64::from(self.u32(name_table + i * 4).ok_or(Failure::Malformed)?);
                out.push(Chunk::new(name, self.string(name).ok_or(Failure::Malformed)?));
            }
        }
        if names != 0 && ordinals != 0 {
            out.push(Chunk::new(ordinals, names * 2));
        }
        Ok(())
    }

    /// Emit entries through the null terminator, including hint/name chunks
    /// only for the table that owns them.
    fn lookups(&self, table: u64, kind: LookupTable, out: &mut Vec<Chunk>) -> Option<u64> {
        let (group, read_names, name_group) = match kind {
            LookupTable::Import => (Some(Group::ImportLookup), true, Some(Group::ImportHintName)),
            LookupTable::Address { read_names } => {
                (Some(Group::ImportAddress), read_names, Some(Group::ImportHintName))
            }
            LookupTable::DelayImport => (None, true, None),
        };
        let word = self.word_size();
        let ordinal = 1u64 << (word * 8 - 1);
        for i in 0..LIMIT as u64 {
            let entry = self.word(table + i * word)?;
            out.push(Chunk { rva: table + i * word, size: word, group });
            if entry == 0 {
                return Some(i);
            }
            if read_names && entry & ordinal == 0 {
                let at = entry & 0x7fff_ffff;
                let len = self.string(at + 2)? + 2;
                out.push(Chunk { rva: at, size: len.next_multiple_of(2), group: name_group });
            }
        }
        None
    }

    fn imports(&self, out: &mut Vec<Chunk>) -> Result<(), Failure> {
        let (rva, _) = self.directory(1).ok_or(Failure::Malformed)?;
        for i in 0..LIMIT as u64 {
            let at = rva + i * 20;
            let descriptor = self.read(at, 20).ok_or(Failure::Malformed)?;
            out.push(Chunk { rva: at, size: 20, group: Some(Group::ImportDirectory) });
            if descriptor.iter().all(|&b| b == 0) {
                break;
            }
            let (lookup, name, address) = (
                u64::from(u32_of(&descriptor, 0)),
                u64::from(u32_of(&descriptor, 12)),
                u64::from(u32_of(&descriptor, 16)),
            );
            if lookup != 0 {
                self.lookups(lookup, LookupTable::Import, out).ok_or(Failure::Malformed)?;
            }
            if address != 0 {
                self.lookups(address, LookupTable::Address { read_names: lookup == 0 }, out)
                    .ok_or(Failure::Malformed)?;
            }
            if name != 0 {
                out.push(Chunk {
                    rva: name,
                    size: self.string(name).ok_or(Failure::Malformed)?,
                    group: Some(Group::ImportDllName),
                });
            }
        }
        Ok(())
    }

    fn delay_imports(&self, out: &mut Vec<Chunk>) -> Result<(), Failure> {
        let (rva, _) = self.directory(13).ok_or(Failure::Malformed)?;
        for i in 0..LIMIT as u64 {
            let at = rva + i * 32;
            let descriptor = self.read(at, 32).ok_or(Failure::Malformed)?;
            out.push(Chunk::new(at, 32));
            if descriptor.iter().all(|&b| b == 0) {
                break;
            }
            // Attribute bit 0: the fields are RVAs, else addresses.
            let base = if u32_of(&descriptor, 0) & 1 == 0 { self.image_base } else { 0 };
            let field = |at: usize| u64::from(u32_of(&descriptor, at)).checked_sub(base);
            let (name, module, address, lookup) = (
                field(4).ok_or(Failure::Malformed)?,
                field(8).ok_or(Failure::Malformed)?,
                field(12).ok_or(Failure::Malformed)?,
                field(16).ok_or(Failure::Malformed)?,
            );
            if module != 0 {
                out.push(Chunk::new(module, self.word_size()));
            }
            let count = if lookup != 0 {
                self.lookups(lookup, LookupTable::DelayImport, out).ok_or(Failure::Malformed)?
            } else {
                0
            };
            if address != 0 {
                for j in 0..=count {
                    out.push(Chunk::new(address + j * self.word_size(), self.word_size()));
                }
            }
            if name != 0 {
                out.push(Chunk::new(name, self.string(name).ok_or(Failure::Malformed)?));
            }
        }
        Ok(())
    }

    fn base_relocations(&self, out: &mut Vec<Chunk>) -> Result<(), Failure> {
        let (rva, size) = self.directory(5).ok_or(Failure::Malformed)?;
        let mut at = 0;
        while at + 8 <= size {
            let block = u64::from(self.u32(rva + at + 4).ok_or(Failure::Malformed)?);
            if block < 8 {
                break;
            }
            out.push(Chunk::new(rva + at, block));
            at += block;
        }
        Ok(())
    }

    fn debug(&self, out: &mut Vec<Chunk>) -> Result<(), Failure> {
        let (rva, size) = self.directory(6).ok_or(Failure::Malformed)?;
        out.push(Chunk::new(rva, size));
        for i in 0..size / 28 {
            let entry = self.read(rva + i * 28, 28).ok_or(Failure::Malformed)?;
            let (data_size, data) = (u32_of(&entry, 16), u32_of(&entry, 20));
            if data_size != 0 && data != 0 {
                out.push(Chunk::new(u64::from(data), u64::from(data_size)));
            }
        }
        Ok(())
    }

    /// The load configuration's guard tables (and SafeSEH's, in PE32):
    /// each `count` entries of four bytes and the stride's extra ones.
    fn guard_tables(&self, out: &mut Vec<Chunk>) -> Result<(), Failure> {
        let (rva, _) = self.directory(10).ok_or(Failure::Malformed)?;
        let size = u64::from(self.u32(rva).ok_or(Failure::Malformed)?);
        let field = |at: u64| -> Option<u64> {
            if at + self.word_size() > size {
                return None;
            }
            self.word(rva + at)
        };
        let (flags_at, tables): (u64, &[(u64, u64)]) = if self.pe32plus {
            (0x90, &[(0x80, 0x88), (0xa0, 0xa8), (0xb0, 0xb8), (0x108, 0x110)])
        } else {
            (0x58, &[(0x40, 0x44), (0x50, 0x54), (0x68, 0x6c), (0x70, 0x74), (0xa4, 0xa8)])
        };
        let flags = if flags_at + 4 <= size { self.u32(rva + flags_at).ok_or(Failure::Malformed)? } else { 0 };
        let stride = 4 + u64::from(flags >> 28);
        for (index, &(table, count)) in tables.iter().enumerate() {
            let (Some(table), Some(count)) = (field(table), field(count)) else {
                continue;
            };
            // PE32's SafeSEH handler table has no stride.
            let stride = if !self.pe32plus && index == 0 { 4 } else { stride };
            if table > self.image_base && count != 0 {
                out.push(Chunk::new(table - self.image_base, count * stride));
            }
        }
        Ok(())
    }
}

/// `chunks` as `module`'s contributions, each with its output section's
/// characteristics, as lld-link records chunks that are not input sections.
pub fn contributions<const MODULE: u16>(image: &Image<'_>, chunks: &[Chunk]) -> Vec<Contribution> {
    chunks
        .iter()
        .filter_map(|chunk| {
            let (section, offset, characteristics) = image.place(chunk.rva)?;
            Some(Contribution {
                module: MODULE,
                section,
                offset,
                size: u32::try_from(chunk.size).ok()?,
                characteristics,
                data_crc: 0,
            })
        })
        .collect()
}

/// One input section or linker-made piece of a group: (section, name,
/// characteristics, offset, size).
pub type Member<'a> = (u16, &'a [u8], u32, u32, u32);

/// lld-link's `S_COFFGROUP`s: per output section, one for each name and
/// characteristics its pieces have, in that order, spanning them all. Only
/// the type and memory bits of the characteristics count; an `.idata`
/// group is writable, as lld-link writes it.
pub fn groups<'a>(members: impl IntoIterator<Item = Member<'a>>) -> Vec<CoffGroup> {
    let mut spans: std::collections::BTreeMap<(u16, &[u8], u32), (u32, u32)> = std::collections::BTreeMap::new();
    for (section, name, characteristics, offset, size) in members {
        let mut characteristics = characteristics & 0xfe00_00e0;
        if name.starts_with(b".idata") {
            characteristics |= 0x8000_0000;
        }
        let end = offset.saturating_add(size);
        spans
            .entry((section, name, characteristics))
            .and_modify(|span| *span = (span.0.min(offset), span.1.max(end)))
            .or_insert((offset, end));
    }
    spans
        .into_iter()
        .map(|((section, name, characteristics), (start, end))| CoffGroup {
            name: name.to_vec(),
            section,
            offset: start,
            size: end - start,
            characteristics,
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn an_address_is_in_the_last_section_that_reaches_it() {
        let mut state = 1u32;
        let mut random = |below: u32| {
            state = state.wrapping_mul(0x41c6_4e6d).wrapping_add(0x3039);
            u64::from((state >> 16) % below)
        };
        let bytes: &[u8] = &[7; 64];
        for case in 0..300 {
            let mut rva = 0;
            let sections: Vec<Header> = (0..1 + random(12))
                .map(|number| {
                    rva = if case % 3 == 0 { random(50) } else { rva + random(6) };
                    let (span, raw_size) = (random(9), random(9));
                    Header { rva, span, raw_off: 0, raw_size, characteristics: number as u32 }
                })
                .collect();
            let ascending = sections.is_sorted_by_key(|header| header.rva);
            assert!(ascending || case % 3 == 0);
            let image =
                Image { bytes: &bytes, sections, ascending, image_base: 0, pe32plus: true, directories: Vec::new() };
            for rva in 0..80 {
                let holds = |span: u64, h: &Header| h.rva <= rva && rva < h.rva + span;
                let place = image.sections.iter().rposition(|h| holds(h.span.max(1), h));
                let found = image.place(rva);
                assert_eq!(found.map(|(number, ..)| usize::from(number) - 1), place);
                assert_eq!(found.and_then(|(number, offset, _)| image.address(number, offset)), place.map(|_| rva));
                let read = image.sections.iter().rposition(|h| holds(h.raw_size, h));
                let fits = read.is_some_and(|at| rva + 2 <= image.sections[at].rva + image.sections[at].raw_size);
                assert_eq!(image.read(rva, 2).is_some(), fits);
            }
        }
    }

    #[test]
    fn groups_span_their_members_and_idata_ones_are_writable() {
        let groups = groups([
            (1, b".text".as_slice(), 0x6050_0020, 0x40, 4),
            (1, b".text", 0x6000_0020, 0, 16),
            (2, b".idata$5", 0x4000_0040, 8, 8),
            (1, b".text$mn", 0x6000_0020, 16, 8),
        ]);
        let summary: Vec<_> =
            groups.iter().map(|g| (g.section, g.name.as_slice(), g.offset, g.size, g.characteristics)).collect();
        assert_eq!(
            summary,
            [
                (1, b".text".as_slice(), 0, 0x44, 0x6000_0020),
                (1, b".text$mn", 16, 8, 0x6000_0020),
                (2, b".idata$5", 8, 8, 0xc000_0040),
            ]
        );
    }
}
