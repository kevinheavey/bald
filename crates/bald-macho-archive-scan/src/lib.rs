//! Symbol-only archive analysis. Selected members still use the full parser.

use anyhow::{Result, bail};
use bald_error::ResultExt as _;
use bald_error_core::ErrorKind;
use bald_macho_input::SymbolName;
use bald_macho_object_checks::linkage::{Names, search};
use bald_macho_read::{array_bounds, command_iter, is_macho, read_at, section_headers, validate_string_table};
use bald_macho_types::{
    LC_LINKER_OPTION, LC_SEGMENT, LC_SEGMENT_64, LC_SYMTAB, MH_MAGIC, MH_OBJECT, Nlist, Nlist64,
    S_ATTR_PURE_INSTRUCTIONS, S_ATTR_SOME_INSTRUCTIONS, SymtabCommand,
};

pub struct ArchiveSymbols<'data> {
    pub defined: Vec<SymbolName<'data>>,
    /// Whether each of `defined` is data, which alone overrides a common.
    pub data: Vec<bool>,
    pub undefined: Vec<SymbolName<'data>>,
}

/// Borrow external names without allocating sections, relocations or local
/// symbols. Autolink commands need the ordinary parser before extraction;
/// unusual symbol-table layouts use it too, keeping their existing semantics.
pub fn scan_archive_symbols<'data>(
    name: &str,
    data: &'data [u8],
) -> bald_error_core::Result<Option<ArchiveSymbols<'data>>> {
    scan(name, data).map_err(|error| bald_macho_read::error_in(name, error)).with_kind(ErrorKind::InvalidInput)
}

fn scan<'data>(name: &str, data: &'data [u8]) -> Result<Option<ArchiveSymbols<'data>>> {
    if !is_macho(data) || data.len() < 28 {
        bail!("{name}: not a Mach-O object");
    }
    let header = bald_macho_read::read_header(data)?;
    let is32 = header.magic == MH_MAGIC;
    if header.filetype != MH_OBJECT {
        bail!("{name}: not a Mach-O relocatable object (filetype {})", header.filetype);
    }
    let mut symtab = None;
    let mut code = vec![true]; // Section 0 is none.
    for (off, command, bytes) in command_iter(data, &header)? {
        let size = bytes.len();
        match command.cmd {
            LC_LINKER_OPTION => return Ok(None),
            LC_SEGMENT | LC_SEGMENT_64 => {
                // The full parser reports a bad header, if the member loads.
                if let Ok(sections) = section_headers(bytes, command.cmd == LC_SEGMENT) {
                    let instructions = S_ATTR_PURE_INSTRUCTIONS | S_ATTR_SOME_INSTRUCTIONS;
                    code.extend(sections.map(|s| s.is_ok_and(|section| section.flags & instructions != 0)));
                }
            }
            LC_SYMTAB => {
                if symtab.is_some() || size < std::mem::size_of::<SymtabCommand>() {
                    return Ok(None);
                }
                symtab = Some(read_at::<SymtabCommand>(data, off, "LC_SYMTAB")?);
            }
            _ => {}
        }
    }
    let Some(table) = symtab else {
        return Ok(None);
    };
    let (entry_size, symbols_end) = if is32 {
        (12, array_bounds::<12>(data, table.symoff as usize, table.nsyms as usize, "symbol table")?)
    } else {
        (16, array_bounds::<16>(data, table.symoff as usize, table.nsyms as usize, "symbol table")?)
    };
    let strings_end = array_bounds::<1>(data, table.stroff as usize, table.strsize as usize, "string table")?;
    let strings = &data[table.stroff as usize..strings_end];
    validate_string_table(name, strings, "string table")?;
    let mut scanned = Scanned {
        member: name,
        strings,
        code: &code,
        symbols: ArchiveSymbols { defined: Vec::new(), data: Vec::new(), undefined: Vec::new() },
    };
    let records = &data[table.symoff as usize..symbols_end];
    let symbols = records.chunks(entry_size).map(|chunk| {
        let symbol: Nlist64 = if is32 {
            Nlist64::from(&bytemuck::pod_read_unaligned::<Nlist>(chunk))
        } else {
            bytemuck::pod_read_unaligned(chunk)
        };
        let offset = symbol.n_strx as usize;
        if offset >= strings.len() {
            bail!("{name}: symbol name offset {offset} is outside its string table");
        }
        Ok(symbol)
    });
    search(symbols, &mut scanned)?;
    Ok(Some(scanned.symbols))
}

struct Scanned<'s, 'data> {
    member: &'s str,
    strings: &'data [u8],
    /// Whether each section has code. Section 0 is none.
    code: &'s [bool],
    symbols: ArchiveSymbols<'data>,
}

impl<'data> Scanned<'_, 'data> {
    #[inline]
    fn name(&self, symbol: &Nlist64) -> SymbolName<'data> {
        let offset = symbol.n_strx as usize;
        SymbolName::new(if offset == 0 { &self.strings[..0] } else { self.string(offset) })
    }

    #[inline]
    fn string(&self, offset: usize) -> &'data [u8] {
        let rest = &self.strings[offset..];
        &rest[..memchr::memchr(0, rest).unwrap()]
    }
}

impl Names<anyhow::Error> for Scanned<'_, '_> {
    #[inline]
    fn define(&mut self, _: usize, symbol: &Nlist64) {
        self.symbols.defined.push(self.name(symbol));
        self.symbols.data.push(symbol.is_defined_sect() && self.code.get(usize::from(symbol.n_sect)) == Some(&false));
    }
    #[inline]
    fn want(&mut self, _: usize, symbol: &Nlist64) {
        self.symbols.undefined.push(self.name(symbol));
    }
    fn want_target(&mut self, _: usize, symbol: &Nlist64) -> Result<()> {
        let target = usize::try_from(symbol.n_value)
            .ok()
            .filter(|&offset| offset != 0 && offset < self.strings.len())
            .ok_or_else(|| anyhow::anyhow!("{}: indirect symbol target is outside its string table", self.member))?;
        self.symbols.undefined.push(SymbolName::new(self.string(target)));
        Ok(())
    }
}
