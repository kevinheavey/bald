//! Symbol-only archive analysis. Selected members still use the full parser.

use anyhow::{Result, bail};
use bald_error::ResultExt as _;
use bald_error_core::ErrorKind;
use bald_macho_read::{array_bounds, command_iter, is_macho, read_at, validate_string_table};
use bald_macho_types::{
    LC_LINKER_OPTION, LC_SYMTAB, MH_MAGIC, MH_OBJECT, MachHeader64, Nlist, Nlist64, SymtabCommand,
};

pub struct ArchiveSymbols<'data> {
    pub defined: Vec<&'data [u8]>,
    pub undefined: Vec<&'data [u8]>,
}

/// Borrow external names without allocating sections, relocations or local
/// symbols. Autolink commands need the ordinary parser before extraction;
/// unusual symbol-table layouts use it too, keeping their existing semantics.
pub fn scan_archive_symbols<'data>(
    name: &str,
    data: &'data [u8],
) -> bald_error_core::Result<Option<ArchiveSymbols<'data>>> {
    scan(name, data).with_kind(ErrorKind::InvalidInput)
}

fn scan<'data>(name: &str, data: &'data [u8]) -> Result<Option<ArchiveSymbols<'data>>> {
    if !is_macho(data) || data.len() < 28 {
        bail!("{name}: not a Mach-O object");
    }
    // A 32-bit header is 28 bytes; pad it so the shared 64-bit layout reads.
    let mut padded = [0u8; 32];
    padded[..data.len().min(32)].copy_from_slice(&data[..data.len().min(32)]);
    let header: MachHeader64 = bytemuck::pod_read_unaligned(&padded);
    let is32 = header.magic == MH_MAGIC;
    if header.filetype != MH_OBJECT {
        bail!("{name}: not a Mach-O relocatable object (filetype {})", header.filetype);
    }
    let mut symtab = None;
    for (off, command, bytes) in command_iter(data, &header)? {
        let size = bytes.len();
        match command.cmd {
            LC_LINKER_OPTION => return Ok(None),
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
    let mut result = ArchiveSymbols { defined: Vec::new(), undefined: Vec::new() };
    let records = &data[table.symoff as usize..symbols_end];
    for chunk in records.chunks(entry_size) {
        let symbol: Nlist64 = if is32 {
            Nlist64::from(&bytemuck::pod_read_unaligned::<Nlist>(chunk))
        } else {
            bytemuck::pod_read_unaligned(chunk)
        };
        let offset = symbol.n_strx as usize;
        if offset >= strings.len() {
            bail!("{name}: symbol name offset {offset} is outside its string table");
        }
        if symbol.is_stab() || !symbol.is_ext() {
            continue;
        }
        let defined = symbol.is_defined_sect()
            || symbol.is_common()
            || symbol.is_absolute()
            || symbol.n_type_field() == bald_macho_types::N_INDR;
        if !defined && !symbol.is_undef() {
            continue;
        }
        let symbol_name = if offset == 0 {
            &strings[..0]
        } else {
            let rest = &strings[offset..];
            &rest[..memchr::memchr(0, rest).unwrap()]
        };
        if defined {
            result.defined.push(symbol_name);
            if symbol.n_type_field() == bald_macho_types::N_INDR {
                let target = usize::try_from(symbol.n_value)
                    .ok()
                    .filter(|&offset| offset != 0 && offset < strings.len())
                    .ok_or_else(|| anyhow::anyhow!("{name}: indirect symbol target is outside its string table"))?;
                let rest = &strings[target..];
                result.undefined.push(&rest[..memchr::memchr(0, rest).unwrap()]);
            }
        } else {
            result.undefined.push(symbol_name);
        }
    }
    Ok(Some(result))
}
