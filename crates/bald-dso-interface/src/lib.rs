//! Everything a link can take from an ELF shared library, as one hash.
//!
//! A program holds none of a library's code or data. While this hash stays the same, a link gives the
//! same output for the library's new contents as for its old ones, and need not run again.
//!
//! The rule is a list of what does *not* count, not of what does: every header field, dynamic tag,
//! symbol field and section is hashed, except for those below, which only say where the library's own
//! contents lie or what they are. `clanker-docs/shared-library-interface.md` gives the reason for each.
//! A library in a form this does not expect has no hash, and a link that read it must run in full.
mod file;

use bald_elf_types as elf;
use bald_failure::Failure;
use file::{Header, Reader, Section, Segment, Symbol, string};
use rustc_hash::FxHashMap;
use twox_hash::XxHash3_128;

/// The rule's version, hashed first: a changed rule never matches an older hash.
const RULE: u64 = 2;

/// Which facts the link that read a library may have used.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Detail {
    /// Any of them.
    All,
    /// Neither the size of a function nor how far a symbol is aligned beyond its section. An edit of a
    /// function's body changes those, and a link reads them only for a SIZE relocation, a COMMON symbol,
    /// and a program's own symbol that takes the size of a library's.
    Ordinary,
}

/// A hash of all that a link reads of shared library `data`, to `detail`. While it stays the same, the
/// link need not read the library again. None if `data` is not a shared library in the usual form.
pub fn hash(data: &[u8], detail: Detail) -> Option<u128> {
    let file = Reader::new(data)?;
    let header = file.header()?;
    let machine = file.u16(18)?;
    let mut read = Read(Vec::with_capacity(data.len() / 16));
    read.number(RULE);
    read.number((detail == Detail::All).into());
    // Class, byte order, OSABI, the type, machine and version, and the flags.
    read.bytes(data.get(..24)?);
    read.number(file.u32(if file.wide { 48 } else { 36 })?.into());

    let segments: Vec<Segment> = (0..header.phnum).map(|at| file.segment(&header, at)).collect::<Option<_>>()?;
    let sections: Vec<Section> = (0..header.shnum).map(|at| file.section(&header, at)).collect::<Option<_>>()?;
    let library = Library { file, header, machine, segments, sections, detail };
    library.segments(&mut read).ok()?;
    library.sections(&mut read).ok()?;
    Some(XxHash3_128::oneshot(&read.0))
}

/// What counts, each part after its length, so that no two libraries give the same bytes.
struct Read(Vec<u8>);

impl Read {
    fn number(&mut self, number: u64) {
        self.0.extend(number.to_le_bytes());
    }
    fn bytes(&mut self, bytes: &[u8]) {
        self.number(bytes.len() as u64);
        self.0.extend(bytes);
    }
}

struct Library<'a> {
    file: Reader<'a>,
    header: Header,
    machine: u16,
    segments: Vec<Segment>,
    sections: Vec<Section>,
    detail: Detail,
}

impl<'a> Library<'a> {
    /// A section's contents. One without any in the file has none, whatever its size. An unused header
    /// that gives a place is not in the usual form, nor is a table that is not aligned as its readers need.
    fn contents(&self, section: &Section) -> Option<&'a [u8]> {
        match section.kind {
            elf::SHT_NOBITS => Some(&[]),
            elf::SHT_NULL if section.size != 0 => None,
            elf::SHT_GNU_HASH if self.file.wide && !section.offset.is_multiple_of(8) => None,
            elf::SHT_GNU_HASH | elf::SHT_HASH | elf::SHT_GNU_VERSYM | elf::SHT_GNU_VERDEF | elf::SHT_GNU_VERNEED
                if !section.offset.is_multiple_of(if section.kind == elf::SHT_GNU_VERSYM { 2 } else { 4 }) =>
            {
                None
            }
            _ => self.file.span(section.offset, section.size),
        }
    }

    /// The segments, but for those that only say where to load what.
    fn segments(&self, read: &mut Read) -> Result<(), Failure> {
        for segment in &self.segments {
            let contents = self.file.span(segment.offset, segment.filesz).ok_or(Failure::Malformed)?;
            if !matches!(segment.kind, elf::PT_LOAD | elf::PT_NULL) {
                read.bytes(&segment.kind.to_le_bytes());
                read.number(segment.flags.into());
                read.number(segment.align);
                read.bytes(if segment.kind == elf::PT_GNU_PROPERTY { contents } else { &[] });
            }
        }
        read.bytes(&[]);
        Ok(())
    }

    fn sections(&self, read: &mut Read) -> Result<(), Failure> {
        let names = self
            .sections
            .get(self.header.shstrndx)
            .filter(|names| names.kind == elf::SHT_STRTAB)
            .ok_or(Failure::Malformed)?;
        let names = self.contents(names).ok_or(Failure::Malformed)?;
        let symbols = self.only(elf::SHT_DYNSYM).ok_or(Failure::Malformed)?;
        let dynamic = self.only(elf::SHT_DYNAMIC).ok_or(Failure::Malformed)?;
        let counts = (self.sections.iter().enumerate())
            .map(|(index, section)| Some(self.counts(index, string(names, section.name)?, section)))
            .collect::<Option<Vec<_>>>()
            .ok_or(Failure::Malformed)?;
        let (mut total, mut tls) = (0u64, false);
        for (index, section) in self.sections.iter().enumerate() {
            let (name, contents) = (
                string(names, section.name).ok_or(Failure::Malformed)?,
                self.contents(section).ok_or(Failure::Malformed)?,
            );
            // Sections that overlap, or tables with part of an entry, are not in the usual form.
            total = total
                .checked_add(contents.len() as u64)
                .filter(|&total| total <= self.file.data.len() as u64)
                .ok_or(Failure::DoesNotFit)?;
            if section.entsize > 1 && section.kind != elf::SHT_PROGBITS && !section.size.is_multiple_of(section.entsize)
            {
                return Err(Failure::Malformed);
            }
            tls |= section.flags & elf::SHF_TLS != 0;
            if !counts[index] {
                continue;
            }
            // The index of the section that it links to does not count, but which of those that count it is.
            let target = section.link as usize;
            let link = self.sections.get(target).ok_or(Failure::Malformed)?;
            if link.kind == elf::SHT_STRTAB && !counts[target] {
                return Err(Failure::Malformed);
            }
            read.number(if counts[target] { counts[..target].iter().filter(|&&one| one).count() as u64 } else { !0 });
            read.bytes(name);
            read.number(section.kind.into());
            read.number(section.flags);
            read.bytes(string(names, link.name).ok_or(Failure::Malformed)?);
            read.number(link.kind.into());
            read.number(section.info.into());
            read.number(section.align);
            read.number(section.entsize);
            if index == symbols {
                self.symbols(section, read)?;
            } else if index == dynamic {
                self.dynamic(section, read)?;
            } else if section.kind == elf::SHT_NOTE {
                self.note(contents, read)?;
            } else {
                read.bytes(contents);
            }
        }
        read.number(tls.into());
        Ok(())
    }

    /// The index of the one section of `kind`.
    fn only(&self, kind: u32) -> Option<usize> {
        let mut found = (0..self.sections.len()).filter(|&at| self.sections[at].kind == kind);
        found.next().filter(|_| found.next().is_none())
    }

    /// Whether a section counts: all do but the library's own code and data, the relocations and tables
    /// that serve them, its full symbol table, and what describes its source. A definition brings what
    /// counts of its section (see [`Self::definition`]).
    fn counts(&self, index: usize, name: &[u8], section: &Section) -> bool {
        let known = elf::SHF_WRITE
            | elf::SHF_ALLOC
            | elf::SHF_EXECINSTR
            | elf::SHF_MERGE
            | elf::SHF_STRINGS
            | elf::SHF_INFO_LINK
            | elf::SHF_TLS;
        // `-gz` compresses what describes the source, which no link reads either.
        let packed = if section.flags & elf::SHF_ALLOC == 0 { elf::SHF_COMPRESSED } else { 0 };
        if name.starts_with(b".gnu.warning") || section.flags & !(known | packed) != 0 {
            return true;
        }
        if section.kind == elf::SHT_NULL {
            return false;
        }
        if section.flags & elf::SHF_ALLOC != 0 {
            return match section.kind {
                elf::SHT_PROGBITS
                | elf::SHT_NOBITS
                | elf::SHT_INIT_ARRAY
                | elf::SHT_FINI_ARRAY
                | elf::SHT_PREINIT_ARRAY
                | elf::SHT_RELA
                | elf::SHT_REL
                | elf::SHT_RELR => false,
                elf::SHT_X86_64_UNWIND => self.machine != elf::EM_X86_64,
                _ => true,
            };
        }
        let strings = index == self.header.shstrndx
            || self.sections.iter().any(|table| table.kind == elf::SHT_SYMTAB && table.link as usize == index);
        let source = section.kind == elf::SHT_PROGBITS
            && (name.starts_with(b".debug_")
                || name.starts_with(b".zdebug_")
                || matches!(name, b".comment" | b".gnu_debuglink" | b".gnu_debugdata" | b".gdb_index"));
        let plain = section.flags & elf::SHF_COMPRESSED == 0;
        !(plain && (section.kind == elf::SHT_SYMTAB || (strings && section.kind == elf::SHT_STRTAB)) || source)
    }

    /// Notes, but for the build ID itself, which differs in every build.
    fn note(&self, contents: &[u8], read: &mut Read) -> Result<(), Failure> {
        let note = Reader { data: contents, ..self.file };
        let build_id = contents.get(12..16) == Some(b"GNU\0")
            && note.u32(0).ok_or(Failure::Malformed)? == 4
            && note.u32(8).ok_or(Failure::Malformed)? == 3;
        if build_id
            && contents.len()
                == 16
                    + (note.u32(4).ok_or(Failure::Malformed)? as usize)
                        .checked_next_multiple_of(4)
                        .ok_or(Failure::DoesNotFit)?
        {
            read.number(contents.len() as u64);
        } else {
            read.bytes(contents);
        }
        Ok(())
    }

    /// The dynamic section: every tag, in order, and the values that are not addresses in the library or
    /// the sizes and counts of its own tables.
    fn dynamic(&self, section: &Section, read: &mut Read) -> Result<(), Failure> {
        let size = if self.file.wide { 16 } else { 8 };
        if section.entsize != size || !section.size.is_multiple_of(size) {
            return Err(Failure::Malformed);
        }
        // A loader reads the segment, and a link the section.
        let mut found = self.segments.iter().filter(|segment| segment.kind == elf::PT_DYNAMIC);
        if found.next().ok_or(Failure::Malformed)?.offset != section.offset || found.next().is_some() {
            return Err(Failure::Malformed);
        }
        let entries = section.size / size;
        read.number(entries);
        for index in 0..entries as usize {
            let (tag, value) = self.file.dynamic(section, index).ok_or(Failure::Malformed)?;
            read.number(tag);
            let place = i64::try_from(tag).is_ok_and(|tag| {
                matches!(
                    tag,
                    elf::DT_PLTRELSZ
                        | elf::DT_PLTGOT
                        | elf::DT_HASH
                        | elf::DT_STRTAB
                        | elf::DT_SYMTAB
                        | elf::DT_RELA
                        | elf::DT_RELASZ
                        | elf::DT_INIT
                        | elf::DT_FINI
                        | elf::DT_REL
                        | elf::DT_RELSZ
                        | elf::DT_JMPREL
                        | elf::DT_INIT_ARRAY
                        | elf::DT_FINI_ARRAY
                        | elf::DT_INIT_ARRAYSZ
                        | elf::DT_FINI_ARRAYSZ
                        | elf::DT_RELR
                        | elf::DT_RELRSZ
                        | elf::DT_GNU_HASH
                        | elf::DT_VERSYM
                        | elf::DT_RELACOUNT
                        | elf::DT_RELCOUNT
                        | elf::DT_VERDEF
                        | elf::DT_VERNEED
                )
            });
            read.number(if place { 0 } else { value });
        }
        Ok(())
    }

    fn symbols(&self, section: &Section, read: &mut Read) -> Result<(), Failure> {
        let size = self.file.symbol_size() as u64;
        if section.entsize != size
            || !section.size.is_multiple_of(size)
            || u64::from(section.info) > section.size / size
        {
            return Err(Failure::Malformed);
        }
        let count = usize::try_from(section.size / size).map_err(|_| Failure::DoesNotFit)?;
        read.number(count as u64);
        // The first symbol at each address, which stands for the address.
        let mut first = FxHashMap::default();
        for index in 0..count {
            let symbol = self.file.symbol(section, index).ok_or(Failure::Malformed)?;
            read.number(symbol.name.into());
            read.number(u64::from(symbol.info) | u64::from(symbol.other) << 8);
            if index < section.info as usize {
                if symbol.binding() != elf::STB_LOCAL {
                    return Err(Failure::Malformed);
                }
                continue;
            }
            self.definition(&symbol, index, &mut first, read)?;
        }
        Ok(())
    }

    /// The size and value of a symbol that is not local. A program never holds the address of what a
    /// library defines, but a copy of its data keeps the alignment that the address shows, goes to
    /// RELRO if the data does, and has all the names of its address. Some readers of the address ask for
    /// the same section too, and others do not.
    fn definition(
        &self,
        symbol: &Symbol,
        index: usize,
        first: &mut FxHashMap<(u64, Option<u16>), usize>,
        read: &mut Read,
    ) -> Result<(), Failure> {
        let reserved = symbol.shndx == elf::SHN_UNDEF || symbol.shndx >= elf::SHN_LORESERVE;
        read.number(if reserved { symbol.shndx.into() } else { u64::MAX });
        if symbol.shndx == elf::SHN_UNDEF {
            read.number(symbol.value);
            read.number(symbol.size);
            return Ok(());
        }
        for section in [None, Some(symbol.shndx)] {
            read.number(*first.entry((symbol.value, section)).or_insert(index) as u64);
        }
        if reserved {
            // An index kept in another table is not understood here.
            if symbol.shndx == elf::SHN_XINDEX {
                return Err(Failure::Malformed);
            }
            read.number(symbol.value);
            read.number(symbol.size);
            return Ok(());
        }
        let section = self.sections.get(usize::from(symbol.shndx)).ok_or(Failure::Malformed)?;
        read.number(section.kind.into());
        read.number(section.flags);
        if symbol.kind() == elf::STT_TLS {
            read.number(symbol.value);
            read.number(symbol.size);
            return Ok(());
        }
        let all = self.detail == Detail::All;
        if matches!(symbol.kind(), elf::STT_FUNC | elf::STT_GNU_IFUNC) {
            read.number(if all { symbol.size } else { 0 });
            // Bit 0 of an ARM function's address says that it is Thumb code.
            read.number(if self.machine == elf::EM_ARM { symbol.value & 1 } else { 0 });
        } else {
            read.number(symbol.size);
        }
        let aligned = symbol.value.trailing_zeros();
        if all {
            read.number(aligned.into());
        }
        if all || !matches!(symbol.kind(), elf::STT_FUNC | elf::STT_GNU_IFUNC) {
            read.number(aligned.min(section.align.max(1).trailing_zeros()).into());
        }
        let relro = self.segments.iter().filter(|segment| segment.kind == elf::PT_GNU_RELRO);
        let mut relro = relro.map(|segment| symbol.value.wrapping_sub(segment.vaddr) < segment.memsz);
        read.number(relro.any(|within| within).into());
        Ok(())
    }
}

#[cfg(test)]
mod tests;
