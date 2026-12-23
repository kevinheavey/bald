//! The few parts of native objects and archives that LTO decisions depend on.
use crate::Error::{self, Unsupported};
use object::elf::{FileHeader64, SHT_RELA};
use object::read::archive::ArchiveFile;
use object::read::elf::{FileHeader, Rela, SectionHeader, Sym};
use object::{Endianness, SymbolIndex};

/// SHF_ALLOC and SHF_EXECINSTR.
pub(super) const CODE: u64 = 6;

pub(super) struct Section {
    pub flags: u64,
    pub size: u64,
}

pub(super) struct Symbol<'a> {
    pub name: &'a [u8],
    pub bind: u8,
    pub kind: u8,
    pub vis: u8,
    /// Zero is undefined. The table of longer indices is out of scope.
    pub section: usize,
    pub value: u64,
    pub size: u64,
}

pub(super) struct Field {
    pub section: usize,
    pub symbol: usize,
    pub kind: u32,
}

pub(super) struct Object<'a> {
    pub kind: u16,
    pub sections: Vec<Section>,
    /// A library's dynamic symbols, else all symbols.
    pub symbols: Vec<Symbol<'a>>,
    pub relas: Vec<Field>,
}

pub(super) fn parse(bytes: &[u8]) -> Result<Object<'_>, Error> {
    let object = read(bytes).map_err(|e| Unsupported(format!("native object: {e}")))?;
    let limits = (object.sections.len(), object.symbols.len().max(1));
    if object.relas.iter().any(|r| r.section >= limits.0 || r.symbol >= limits.1) {
        return Err(Unsupported("native object: relocation outside the tables".into()));
    }
    Ok(object)
}

fn read(bytes: &[u8]) -> Result<Object<'_>, object::Error> {
    let header = FileHeader64::<Endianness>::parse(bytes)?;
    let e = header.endian()?;
    let table = header.sections(e, bytes)?;
    let kind = header.e_type(e);
    let list = if kind == object::elf::ET_DYN { object::elf::SHT_DYNSYM } else { object::elf::SHT_SYMTAB };
    let rows = table.symbols(e, bytes, list)?;
    let sections = table.iter().map(|s| Section { flags: s.sh_flags(e), size: s.sh_size(e) }).collect::<Vec<_>>();
    let mut symbols = Vec::new();
    for s in rows.iter() {
        symbols.push(Symbol {
            name: s.name(e, rows.strings())?,
            bind: s.st_bind(),
            kind: s.st_type(),
            vis: s.st_visibility(),
            section: s.st_shndx(e).into(),
            value: s.st_value(e),
            size: s.st_size(e),
        });
    }
    let mut relas = Vec::new();
    for s in table.iter().filter(|s| s.sh_type(e) == SHT_RELA) {
        let section = s.sh_info(e) as usize;
        for r in s.rela(e, bytes)?.map_or(&[][..], |(rows, _)| rows) {
            let symbol = r.symbol(e, false).map_or(0, |SymbolIndex(i)| i);
            relas.push(Field { section, symbol, kind: r.r_type(e, false) });
        }
    }
    Ok(Object { kind, sections, symbols, relas })
}

/// The names in an archive's index.
pub(super) fn exports(bytes: &[u8]) -> Result<Vec<&[u8]>, Error> {
    let bad = |e: object::Error| Unsupported(format!("native archive: {e}"));
    let archive = ArchiveFile::parse(bytes).map_err(bad)?;
    let mut names = Vec::new();
    match archive.symbols().map_err(bad)? {
        Some(index) => {
            for row in index {
                names.push(row.map_err(bad)?.name());
            }
        }
        // An empty archive needs no index.
        None if archive.members().next().is_none() => {}
        None => return Err(Unsupported("native archive without an index".into())),
    }
    Ok(names)
}
