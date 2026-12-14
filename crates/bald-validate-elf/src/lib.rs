//! Strict ELF64 records for the independent static-link checker.
//! Keep wire indices (including index zero) and symbol names as bytes.
#![forbid(unsafe_code)]

pub mod dynamic;
pub mod hash;
pub mod properties;
pub mod storage;

use object::LittleEndian as Le;
use object::elf;
use object::read::elf::{FileHeader, ProgramHeader, SectionHeader};

#[derive(Debug)]
pub enum ReadError {
    Unsupported(String),
    Malformed(String),
}

impl From<String> for ReadError {
    fn from(message: String) -> Self {
        Self::Malformed(message)
    }
}

impl From<&str> for ReadError {
    fn from(message: &str) -> Self {
        Self::Malformed(message.to_owned())
    }
}

impl std::fmt::Display for ReadError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Unsupported(s) | Self::Malformed(s) => f.write_str(s),
        }
    }
}

impl std::error::Error for ReadError {}

/// ELF section names eligible for __start_NAME and __stop_NAME.
pub fn is_identifier(name: &[u8]) -> bool {
    name.first().is_some_and(|b| !b.is_ascii_digit()) && name.iter().all(|b| b.is_ascii_alphanumeric() || *b == b'_')
}

#[derive(Debug)]
pub struct Elf<'a> {
    pub kind: u16,
    pub entry: u64,
    pub phoff: u64,
    pub sections: Vec<Section<'a>>,
    pub segments: Vec<Segment>,
    pub symbols: Vec<Symbol<'a>>,
    pub relas: Vec<Rela>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Section<'a> {
    pub name: &'a [u8],
    pub kind: u32,
    pub flags: u64,
    pub addr: u64,
    pub offset: u64,
    pub size: u64,
    pub align: u64,
    pub entsize: u64,
    pub link: usize,
    pub info: usize,
    /// Empty for NOBITS, even when the memory size is nonzero.
    pub data: &'a [u8],
}

#[derive(Debug, Clone, Copy)]
pub struct Segment {
    pub kind: u32,
    pub flags: u32,
    pub offset: u64,
    pub vaddr: u64,
    pub filesz: u64,
    pub memsz: u64,
    pub align: u64,
}

#[derive(Debug, Clone, Copy)]
pub struct Symbol<'a> {
    pub name: &'a [u8],
    pub bind: u8,
    pub kind: u8,
    pub vis: u8,
    /// May also contain SHN_UNDEF, SHN_ABS or SHN_COMMON.
    pub section: usize,
    pub value: u64,
    pub size: u64,
}

#[derive(Debug, Clone, Copy)]
pub struct Rela {
    /// Input section to which the field belongs (sh_info).
    pub section: usize,
    pub offset: u64,
    pub kind: u32,
    pub symbol: usize,
    pub addend: i64,
}

fn name(table: &[u8], offset: u32) -> Result<&[u8], String> {
    let tail = table.get(offset as usize..).ok_or("name offset outside string table")?;
    let end = tail.iter().position(|&b| b == 0).ok_or("unterminated ELF name")?;
    Ok(&tail[..end])
}

fn strings<'a>(table: &[elf::SectionHeader64<Le>], index: usize, data: &'a [u8]) -> Result<&'a [u8], String> {
    let header = table.get(index).filter(|h| h.sh_type(Le) == elf::SHT_STRTAB).ok_or("expected string table")?;
    let bytes = header.data(Le, data).map_err(|e| e.to_string())?;
    if bytes.first() != Some(&0) || bytes.last() != Some(&0) {
        return Err("missing string table sentinel".into());
    }
    Ok(bytes)
}

fn symbols<'a>(
    headers: &[elf::SectionHeader64<Le>],
    table: &Section<'a>,
    data: &'a [u8],
) -> Result<Vec<Symbol<'a>>, ReadError> {
    let names = strings(headers, table.link, data)?;
    let rows = object::pod::slice_from_all_bytes::<elf::Sym64<Le>>(table.data).map_err(|_| "partial symbol record")?;
    if table.info == 0 || table.info > rows.len() || table.data.get(..24) != Some(&[0; 24]) {
        return Err("invalid symbol table prefix".into());
    }
    let mut result = Vec::with_capacity(rows.len());
    for (index, row) in rows.iter().enumerate() {
        let section = row.st_shndx.get(Le);
        if section == elf::SHN_XINDEX || row.st_other > 3 {
            return Err(ReadError::Unsupported(format!("metadata on symbol {index}")));
        }
        if !matches!(section, elf::SHN_ABS | elf::SHN_COMMON) && usize::from(section) >= headers.len() {
            return Err(format!("invalid section on symbol {index}").into());
        }
        if (index < table.info) != (row.st_bind() == elf::STB_LOCAL) {
            return Err(format!("symbol {index} contradicts the first global index").into());
        }
        result.push(Symbol {
            name: name(names, row.st_name.get(Le))?,
            bind: row.st_bind(),
            kind: row.st_type(),
            vis: row.st_visibility(),
            section: usize::from(section),
            value: row.st_value.get(Le),
            size: row.st_size.get(Le),
        });
    }
    Ok(result)
}

/// Ordinary RELAs use the static symbol table. ET_DYN loader writes are checked separately.
pub fn relocations(kind: u16, sections: &[Section<'_>], symbol_count: usize) -> Result<Vec<Rela>, String> {
    let symtab = sections.iter().position(|s| s.kind == elf::SHT_SYMTAB);
    // The caller already proved these extents are disjoint in the file.
    // Avoid geometric growth when retaining many input objects at once.
    let tables = sections.iter().filter(|s| s.kind == elf::SHT_RELA && (kind != elf::ET_DYN || s.flags & 2 == 0));
    let iplt =
        |s: &Section| kind == elf::ET_EXEC && s.name == b".rela.iplt" && s.flags == 2 && s.link == 0 && s.info == 0;
    let count = tables.clone().filter(|s| !iplt(s)).map(|s| s.data.len() / 24).sum();
    let mut result = Vec::with_capacity(count);
    for table in tables {
        // Static IRELATIVE rows have no symbol table. The IPLT checker
        // consumes every such row directly from its allocated payload.
        if iplt(table) {
            if !table.size.is_multiple_of(24) {
                return Err("partial IPLT record".into());
            }
            continue;
        }
        if Some(table.link) != symtab || table.info == 0 || table.info >= sections.len() {
            return Err("invalid RELA symbol table or target section".into());
        }
        let entries =
            object::pod::slice_from_all_bytes::<elf::Rela64<Le>>(table.data).map_err(|_| "partial RELA record")?;
        for row in entries {
            let symbol = row.r_sym(Le, false) as usize;
            if symbol >= symbol_count {
                return Err(format!("invalid RELA symbol {symbol}"));
            }
            result.push(Rela {
                section: table.info,
                offset: row.r_offset.get(Le),
                kind: row.r_type(Le, false),
                symbol,
                addend: row.r_addend.get(Le),
            });
        }
    }
    Ok(result)
}

fn segments(header: &elf::FileHeader64<Le>, data: &[u8]) -> Result<Vec<Segment>, String> {
    let records = header.program_headers(Le, data).map_err(|e| e.to_string())?;
    records
        .iter()
        .enumerate()
        .map(|(i, raw)| {
            let segment = Segment {
                kind: raw.p_type(Le),
                flags: raw.p_flags(Le),
                offset: raw.p_offset(Le),
                vaddr: raw.p_vaddr(Le),
                filesz: raw.p_filesz(Le),
                memsz: raw.p_memsz(Le),
                align: raw.p_align(Le),
            };
            if segment.filesz != 0 && raw.data(Le, data).is_err() {
                return Err(format!("segment {i} exceeds the file"));
            }
            if segment.vaddr.checked_add(segment.memsz).is_none()
                || (segment.align > 1 && !segment.align.is_power_of_two())
                || (segment.kind == elf::PT_LOAD
                    && (segment.filesz > segment.memsz
                        || segment.offset % segment.align.max(1) != segment.vaddr % segment.align.max(1)))
            {
                return Err(format!("invalid segment {i} geometry"));
            }
            Ok(segment)
        })
        .collect()
}

/// Read all records in the ordinary, single-static-symbol-table ELF64 profile.
/// Unsupported features and incomplete records both prevent a successful read.
pub fn parse(data: &[u8]) -> Result<Elf<'_>, ReadError> {
    read(data, elf::EM_X86_64, None, false)
}

/// Read ET_DYN. Loader tables remain section bytes, independently of optional retained RELAs.
pub fn parse_pie(data: &[u8]) -> Result<Elf<'_>, ReadError> {
    read(data, elf::EM_X86_64, Some(elf::ET_DYN), false)
}

/// Fixed-address executables also carry dynamic records when linked
/// against shared objects. Keep this explicit to preserve the static reader.
pub fn parse_dynamic_exec(data: &[u8]) -> Result<Elf<'_>, ReadError> {
    read(data, elf::EM_X86_64, Some(elf::ET_EXEC), false)
}

/// Static little-endian AArch64 inputs for the separate direct-object profile.
pub fn parse_aarch64(data: &[u8]) -> Result<Elf<'_>, ReadError> {
    read(data, elf::EM_AARCH64, None, false)
}

/// Static little-endian RISC-V LP64, integer calling convention.
pub fn parse_riscv64(data: &[u8]) -> Result<Elf<'_>, ReadError> {
    read(data, elf::EM_RISCV, None, false)
}

/// Read a separate debug file, leaving compressed DWARF payloads and
/// their compression headers intact for validation by the caller.
pub fn parse_companion(data: &[u8]) -> Result<Elf<'_>, ReadError> {
    read(data, elf::EM_X86_64, None, true)
}

fn read(data: &[u8], machine: u16, dynamic: Option<u16>, companion: bool) -> Result<Elf<'_>, ReadError> {
    let header = elf::FileHeader64::<Le>::parse(data).map_err(|e| e.to_string())?;
    let kind = header.e_type(Le);
    if !header.is_little_endian()
        || header.e_machine(Le) != machine
        || machine == elf::EM_AARCH64 && (header.e_flags(Le) != 0 || data[7..9] != [0, 0])
        || machine == elf::EM_RISCV && (header.e_flags(Le) & !elf::EF_RISCV_RVC != 0 || data[7..9] != [0, 0])
        || !matches!(kind, elf::ET_REL | elf::ET_EXEC | elf::ET_DYN)
        || dynamic.map_or(kind == elf::ET_DYN, |expected| expected != kind)
    {
        return Err(ReadError::Unsupported("ELF target or type".into()));
    }
    if machine == elf::EM_X86_64 {
        // glibc checks the complete identification block before using a
        // provider. Linux accepts both the System V and GNU spellings.
        // Later GNU ABI versions depend on the loader's feature set.
        let ident = &header.e_ident;
        if ident.padding != [0; 7] {
            return Err("nonzero ELF identification padding".into());
        }
        if ident.os_abi == elf::ELFOSABI_NONE && ident.abi_version != 0 {
            return Err("nonzero System V ABI version".into());
        }
        if !matches!(ident.os_abi, elf::ELFOSABI_NONE | elf::ELFOSABI_GNU)
            || ident.abi_version != 0
            || header.e_flags(Le) != 0
        {
            return Err(ReadError::Unsupported("x86-64 Linux ABI or processor flags".into()));
        }
    }
    if header.e_ehsize(Le) != 64 || header.e_version(Le) != 1 {
        return Err("invalid ELF header size or version".into());
    }
    let phoff = header.e_phoff(Le);
    let shoff = header.e_shoff(Le);
    let shnum = header.e_shnum(Le);
    if header.e_phnum(Le) == elf::PN_XNUM
        || shnum >= elf::SHN_LORESERVE
        || (shoff != 0 && shnum == 0)
        || header.e_shstrndx(Le) == elf::SHN_XINDEX
    {
        return Err(ReadError::Unsupported("extended ELF numbering".into()));
    }
    if (phoff == 0) != (header.e_phnum(Le) == 0)
        || (phoff != 0 && phoff < 64)
        || (shoff == 0 && (shnum != 0 || header.e_shstrndx(Le) != 0))
        || (shoff != 0 && shoff < 64)
    {
        return Err("invalid ELF table location".into());
    }
    let segments = segments(header, data)?;
    let headers = header.section_headers(Le, data).map_err(|e| e.to_string())?;
    let names = if headers.is_empty() {
        &[][..]
    } else {
        if object::pod::bytes_of(&headers[0]) != [0; 64] {
            return Err("invalid null section".into());
        }
        strings(headers, usize::from(header.e_shstrndx(Le)), data)?
    };
    let mut sections = Vec::with_capacity(headers.len());
    let mut symtab = None;
    for (index, raw) in headers.iter().enumerate() {
        let section = Section {
            name: name(names, raw.sh_name(Le))?,
            kind: raw.sh_type(Le),
            flags: raw.sh_flags(Le),
            addr: raw.sh_addr(Le),
            offset: raw.sh_offset(Le),
            size: raw.sh_size(Le),
            align: raw.sh_addralign(Le),
            entsize: raw.sh_entsize(Le),
            link: raw.sh_link(Le) as usize,
            info: raw.sh_info(Le) as usize,
            // A zero-size contribution need not have a backing file range.
            data: if raw.sh_size(Le) == 0 {
                &[]
            } else {
                raw.data(Le, data).map_err(|_| format!("section {index} exceeds the file"))?
            },
        };
        if section.link >= headers.len()
            || section.addr.checked_add(section.size).is_none()
            || (section.align > 1 && !section.align.is_power_of_two())
        {
            return Err(format!("invalid section {index} metadata").into());
        }
        if section.flags & u64::from(elf::SHF_COMPRESSED) != 0
            && !(companion
                && kind == elf::ET_EXEC
                && section.kind == elf::SHT_PROGBITS
                && section.flags & 2 == 0
                && section.name.starts_with(b".debug_"))
        {
            return Err(ReadError::Unsupported(format!("compressed section {index}")));
        }
        match section.kind {
            elf::SHT_RELA | elf::SHT_DYNSYM | elf::SHT_RELR if dynamic.is_some() => {
                let width = if section.kind == elf::SHT_RELR { 8 } else { 24 };
                if section.entsize != width || !section.size.is_multiple_of(width) {
                    return Err(format!("invalid dynamic table width in section {index}").into());
                }
            }
            elf::SHT_SYMTAB | elf::SHT_RELA => {
                if raw.sh_entsize(Le) != 24 {
                    return Err(format!("wrong entry size in section {index}").into());
                }
                if section.kind == elf::SHT_SYMTAB && symtab.replace(index).is_some() {
                    return Err(ReadError::Unsupported("multiple symbol tables".into()));
                }
            }
            elf::SHT_REL | elf::SHT_RELR | elf::SHT_DYNSYM | elf::SHT_SYMTAB_SHNDX => {
                return Err(ReadError::Unsupported(format!("section type {}", section.kind)));
            }
            _ => {}
        }
        sections.push(section);
    }
    // File-backed sections cannot claim the same bytes. In particular a
    // repeated RELA extent must not multiply the records we allocate below.
    // The object reader has already checked each range against data.len().
    let mut ranges = vec![(0, 64), (phoff, 56 * segments.len() as u64), (shoff, 64 * headers.len() as u64)];
    ranges.extend(sections.iter().map(|s| (s.offset, s.data.len() as u64)));
    ranges.retain(|&(_, len)| len != 0);
    ranges.sort_unstable();
    for pair in ranges.windows(2) {
        if pair[0].0 + pair[0].1 > pair[1].0 {
            return Err("overlapping ELF file records".into());
        }
    }
    let symbols = match symtab {
        Some(i) => symbols(headers, &sections[i], data)?,
        None => Vec::new(),
    };
    let relas = if dynamic.is_some() { Vec::new() } else { relocations(kind, &sections, symbols.len())? };
    Ok(Elf { kind, entry: header.e_entry(Le), phoff, sections, segments, symbols, relas })
}
