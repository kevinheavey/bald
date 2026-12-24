//! The headers of an ELF file of either class and byte order. Nothing here is guessed: a field outside
//! of the file, or a form that ordinary linkers do not write, reads as none.

#[derive(Clone, Copy)]
pub struct Reader<'a> {
    pub data: &'a [u8],
    pub wide: bool,
    pub big: bool,
}

pub struct Header {
    pub shoff: u64,
    pub phoff: u64,
    pub phnum: usize,
    pub shnum: usize,
    pub shstrndx: usize,
}

#[derive(Clone, Copy)]
pub struct Section {
    pub name: u32,
    pub kind: u32,
    pub flags: u64,
    pub offset: u64,
    pub size: u64,
    pub link: u32,
    pub info: u32,
    pub align: u64,
    pub entsize: u64,
}

pub struct Segment {
    pub kind: u32,
    pub flags: u32,
    pub offset: u64,
    pub vaddr: u64,
    pub filesz: u64,
    pub memsz: u64,
    pub align: u64,
}

pub struct Symbol {
    pub name: u32,
    pub info: u8,
    pub other: u8,
    pub shndx: u16,
    pub value: u64,
    pub size: u64,
}

impl Symbol {
    pub fn kind(&self) -> u8 {
        self.info & 0xf
    }
    pub fn binding(&self) -> u8 {
        self.info >> 4
    }
}

impl<'a> Reader<'a> {
    pub fn new(data: &'a [u8]) -> Option<Self> {
        let ident = data.get(..16)?;
        if !ident.starts_with(&bald_elf_types::ELF_MAGIC) || ident[6] != 1 {
            return None;
        }
        let wide = match ident[4] {
            1 => false,
            2 => true,
            _ => return None,
        };
        let big = match ident[5] {
            1 => false,
            2 => true,
            _ => return None,
        };
        Some(Self { data, wide, big })
    }

    fn bytes<const N: usize>(&self, at: usize) -> Option<[u8; N]> {
        self.data.get(at..at.checked_add(N)?)?.try_into().ok()
    }
    pub fn u16(&self, at: usize) -> Option<u16> {
        let bytes = self.bytes(at)?;
        Some(if self.big { u16::from_be_bytes(bytes) } else { u16::from_le_bytes(bytes) })
    }
    pub fn u32(&self, at: usize) -> Option<u32> {
        let bytes = self.bytes(at)?;
        Some(if self.big { u32::from_be_bytes(bytes) } else { u32::from_le_bytes(bytes) })
    }
    fn u64(&self, at: usize) -> Option<u64> {
        let bytes = self.bytes(at)?;
        Some(if self.big { u64::from_be_bytes(bytes) } else { u64::from_le_bytes(bytes) })
    }
    /// An address, offset or size of the file's class.
    pub fn word(&self, at: usize) -> Option<u64> {
        if self.wide { self.u64(at) } else { self.u32(at).map(u64::from) }
    }
    /// A field at one place in a 64-bit record and at another in a 32-bit one.
    fn either(&self, at: usize, wide: usize, narrow: usize) -> Option<usize> {
        at.checked_add(if self.wide { wide } else { narrow })
    }

    pub fn span(&self, offset: u64, size: u64) -> Option<&'a [u8]> {
        let start = usize::try_from(offset).ok()?;
        self.data.get(start..start.checked_add(usize::try_from(size).ok()?)?)
    }

    /// The header of a shared object whose tables have their usual entry sizes and counts.
    pub fn header(&self) -> Option<Header> {
        let half = |wide, narrow| self.u16(if self.wide { wide } else { narrow });
        let sizes = (half(52, 40)?, half(54, 42)?, half(58, 46)?);
        if self.u16(16)? != bald_elf_types::ET_DYN
            || self.u32(20)? != 1
            || sizes != if self.wide { (64, 56, 64) } else { (52, 32, 40) }
        {
            return None;
        }
        let (phnum, shnum, shstrndx) = (half(56, 44)?, half(60, 48)?, half(62, 50)?);
        // Counts that do not fit are kept in the first section header.
        if phnum == 0 || phnum == 0xffff || shnum == 0 || shstrndx >= shnum || shnum >= 0xff00 {
            return None;
        }
        Some(Header {
            phoff: self.word(if self.wide { 32 } else { 28 })?,
            shoff: self.word(if self.wide { 40 } else { 32 })?,
            phnum: phnum.into(),
            shnum: shnum.into(),
            shstrndx: shstrndx.into(),
        })
    }

    /// Where record `index` of a table is, if the table is aligned as the records' readers need.
    fn record(&self, table: u64, index: usize, size: usize) -> Option<usize> {
        let table = usize::try_from(table).ok().filter(|table| table.is_multiple_of(if self.wide { 8 } else { 4 }))?;
        table.checked_add(index.checked_mul(size)?)
    }

    pub fn segment(&self, header: &Header, index: usize) -> Option<Segment> {
        let at = self.record(header.phoff, index, if self.wide { 56 } else { 32 })?;
        let word = |wide, narrow| self.word(self.either(at, wide, narrow)?);
        Some(Segment {
            kind: self.u32(at)?,
            flags: self.u32(self.either(at, 4, 24)?)?,
            offset: word(8, 4)?,
            vaddr: word(16, 8)?,
            filesz: word(32, 16)?,
            memsz: word(40, 20)?,
            align: word(48, 28)?,
        })
    }

    pub fn section(&self, header: &Header, index: usize) -> Option<Section> {
        let at = self.record(header.shoff, index, if self.wide { 64 } else { 40 })?;
        let word = |wide, narrow| self.word(self.either(at, wide, narrow)?);
        Some(Section {
            name: self.u32(at)?,
            kind: self.u32(at + 4)?,
            flags: word(8, 8)?,
            offset: word(24, 16)?,
            size: word(32, 20)?,
            link: self.u32(self.either(at, 40, 24)?)?,
            info: self.u32(self.either(at, 44, 28)?)?,
            align: word(48, 32)?,
            entsize: word(56, 36)?,
        })
    }

    pub fn symbol_size(&self) -> usize {
        if self.wide { 24 } else { 16 }
    }

    pub fn symbol(&self, table: &Section, index: usize) -> Option<Symbol> {
        let at = self.record(table.offset, index, self.symbol_size())?;
        let info = self.either(at, 4, 12)?;
        let [info_byte, other] = self.bytes(info)?;
        Some(Symbol {
            name: self.u32(at)?,
            info: info_byte,
            other,
            shndx: self.u16(info + 2)?,
            value: self.word(self.either(at, 8, 4)?)?,
            size: self.word(self.either(at, 16, 8)?)?,
        })
    }

    /// Entry `index` of a dynamic section: its tag and value.
    pub fn dynamic(&self, table: &Section, index: usize) -> Option<(u64, u64)> {
        let width = if self.wide { 8 } else { 4 };
        let at = self.record(table.offset, index, 2 * width)?;
        Some((self.word(at)?, self.word(at + width)?))
    }
}

pub fn string(table: &[u8], at: u32) -> Option<&[u8]> {
    let rest = table.get(at as usize..)?;
    rest.iter().position(|&byte| byte == 0).map(|end| &rest[..end])
}
