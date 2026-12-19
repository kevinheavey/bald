//! Just enough of an ELF64 little-endian reader for the runner's checks:
//! section names, symbol tables, `.dynamic` and the program headers.

use std::path::Path;

pub const SHT_DYNSYM: u32 = 11;
pub const SHT_SYMTAB: u32 = 2;
pub const SHT_DYNAMIC: u32 = 6;
pub const PT_INTERP: u32 = 3;
pub const PT_DYNAMIC: u32 = 2;
pub const DT_NEEDED: u64 = 1;
pub const DT_SONAME: u64 = 14;

pub struct Section {
    pub name: String,
    pub kind: u32,
    pub addr: u64,
    pub offset: u64,
    pub size: u64,
    pub link: u32,
}

pub struct Segment {
    pub kind: u32,
    pub offset: u64,
    pub filesz: u64,
}

#[derive(Clone, Debug)]
pub struct Symbol {
    pub name: String,
    pub value: u64,
    pub size: u64,
    pub bind: u8,
    pub kind: u8,
    pub shndx: u16,
}

pub struct Elf {
    pub data: Vec<u8>,
    pub kind: u16,
    pub sections: Vec<Section>,
    pub segments: Vec<Segment>,
}

impl Elf {
    pub fn read(path: &Path) -> Result<Self, String> {
        let data = std::fs::read(path).map_err(|error| format!("read {}: {error}", path.display()))?;
        Self::parse(data).map_err(|error| format!("{}: {error}", path.display()))
    }

    fn parse(data: Vec<u8>) -> Result<Self, String> {
        if data.len() < 64 || &data[..4] != b"\x7fELF" || data[4] != 2 || data[5] != 1 {
            return Err("not a 64-bit little-endian ELF file".to_owned());
        }
        let mut elf = Self { kind: 0, data, sections: Vec::new(), segments: Vec::new() };
        elf.kind = elf.u16(16)?;
        let (phoff, shoff) = (elf.u64(32)?, elf.u64(40)?);
        let (phnum, shnum, shstrndx) = (elf.u16(56)?, elf.u16(60)?, elf.u16(62)?);
        for n in 0..u64::from(phnum) {
            let at = phoff + n * 56;
            elf.segments.push(Segment { kind: elf.u32(at)?, offset: elf.u64(at + 8)?, filesz: elf.u64(at + 32)? });
        }
        let mut names = Vec::new();
        for n in 0..u64::from(shnum) {
            let at = shoff + n * 64;
            names.push(elf.u32(at)?);
            elf.sections.push(Section {
                name: String::new(),
                kind: elf.u32(at + 4)?,
                addr: elf.u64(at + 16)?,
                offset: elf.u64(at + 24)?,
                size: elf.u64(at + 32)?,
                link: elf.u32(at + 40)?,
            });
        }
        if let Some(strings) = elf.sections.get(usize::from(shstrndx)).map(|s| s.offset) {
            for (n, name) in names.into_iter().enumerate() {
                elf.sections[n].name = elf.string(strings + u64::from(name))?;
            }
        }
        Ok(elf)
    }

    fn bytes(&self, at: u64, len: u64) -> Result<&[u8], String> {
        usize::try_from(at)
            .ok()
            .and_then(|at| self.data.get(at..at.checked_add(len as usize)?))
            .ok_or_else(|| format!("truncated at {at:#x}"))
    }

    fn u16(&self, at: u64) -> Result<u16, String> {
        Ok(u16::from_le_bytes(self.bytes(at, 2)?.try_into().unwrap()))
    }

    fn u32(&self, at: u64) -> Result<u32, String> {
        Ok(u32::from_le_bytes(self.bytes(at, 4)?.try_into().unwrap()))
    }

    fn u64(&self, at: u64) -> Result<u64, String> {
        Ok(u64::from_le_bytes(self.bytes(at, 8)?.try_into().unwrap()))
    }

    fn string(&self, at: u64) -> Result<String, String> {
        let tail = self.data.get(at as usize..).ok_or_else(|| format!("string at {at:#x} out of range"))?;
        let end = tail.iter().position(|byte| *byte == 0).unwrap_or(tail.len());
        Ok(String::from_utf8_lossy(&tail[..end]).into_owned())
    }

    pub fn section(&self, name: &str) -> Option<&Section> {
        self.sections.iter().find(|section| section.name == name)
    }

    /// The symbols of the first section of type `kind`, the null one dropped.
    pub fn symbols(&self, kind: u32) -> Result<Vec<Symbol>, String> {
        let Some(table) = self.sections.iter().find(|section| section.kind == kind) else {
            return Ok(Vec::new());
        };
        let strings = self.sections.get(table.link as usize).ok_or("symbol table without strings")?.offset;
        (1..table.size / 24)
            .map(|n| {
                let at = table.offset + n * 24;
                let info = self.bytes(at + 4, 1)?[0];
                Ok(Symbol {
                    name: self.string(strings + u64::from(self.u32(at)?))?,
                    bind: info >> 4,
                    kind: info & 0xf,
                    shndx: self.u16(at + 6)?,
                    value: self.u64(at + 8)?,
                    size: self.u64(at + 16)?,
                })
            })
            .collect()
    }

    /// `.dynamic` entries, string values resolved through its string table.
    pub fn dynamic(&self) -> Result<Vec<(u64, u64)>, String> {
        let Some(table) = self.sections.iter().find(|section| section.kind == SHT_DYNAMIC) else {
            return Ok(Vec::new());
        };
        let mut entries = Vec::new();
        for n in 0..table.size / 16 {
            let tag = self.u64(table.offset + n * 16)?;
            if tag == 0 {
                break;
            }
            entries.push((tag, self.u64(table.offset + n * 16 + 8)?));
        }
        Ok(entries)
    }

    pub fn dynamic_string(&self, offset: u64) -> Result<String, String> {
        let table = self.sections.iter().find(|section| section.kind == SHT_DYNAMIC).ok_or("no .dynamic")?;
        let strings = self.sections.get(table.link as usize).ok_or(".dynamic without strings")?;
        self.string(strings.offset + offset)
    }

    pub fn interp(&self) -> Result<Option<String>, String> {
        self.segments
            .iter()
            .find(|segment| segment.kind == PT_INTERP)
            .map(|segment| {
                let bytes = self.bytes(segment.offset, segment.filesz)?;
                Ok(String::from_utf8_lossy(bytes).trim_end_matches('\0').to_owned())
            })
            .transpose()
    }

    pub fn has_segment(&self, kind: u32) -> bool {
        self.segments.iter().any(|segment| segment.kind == kind)
    }
}
