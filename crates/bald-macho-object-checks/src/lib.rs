//! Reads and checks single sections and symbols of a Mach-O object, and the
//! names in its string table.

pub mod linkage;

use anyhow::{Result, bail};
use bald_error::implementation::integer_context_message;
use bald_macho_read::array_bounds;
use bald_macho_section_name::SectionName;
use bald_macho_types::{N_ABS, N_INDR, N_PBUD, N_SECT, N_UNDF, Nlist64, SECTION_TYPE, Section64, SymtabCommand};

/// ld64 aligns each 4/8/16-byte literal naturally whatever the header says
/// (`alignmentForAtom`).
#[inline(always)]
pub fn natural_alignment(sc: &Section64) -> u32 {
    match sc.flags & SECTION_TYPE {
        bald_macho_types::S_4BYTE_LITERALS => sc.align.max(2),
        bald_macho_types::S_8BYTE_LITERALS => sc.align.max(3),
        bald_macho_types::S_16BYTE_LITERALS => sc.align.max(4),
        _ => sc.align,
    }
}

/// Readers step through 32-byte records; a shorter one (an assembler's
/// 4-byte LSDA field) would shift every field after it.
#[inline(always)]
pub fn check_unwind(name: &str, sectname: &SectionName, size: u64) -> Result<()> {
    if *sectname == "__compact_unwind" && !size.is_multiple_of(32) {
        return Err(uneven_unwind(name));
    }
    Ok(())
}

/// Refuse a section whose bytes are not in the file, or whose last string
/// has no end. `section_bytes` slices them without a bounds check.
#[inline(always)]
pub fn check_contents(name: &str, data: &[u8], sc: &Section64) -> Result<()> {
    if bald_macho_types::is_zerofill_type(sc.flags) || sc.size == 0 {
        return Ok(());
    }
    let size = usize::try_from(sc.size).map_err(|conversion_error| {
        integer_context_message(conversion_error, format!("{name}: section size exceeds memory"))
    })?;
    let end = array_bounds::<1>(data, sc.offset as usize, size, "section data")?;
    if sc.flags & SECTION_TYPE == bald_macho_types::S_CSTRING_LITERALS && data[end - 1] != 0 {
        bail!("{name}: C string section is not null terminated");
    }
    Ok(())
}

#[cold]
pub fn bad_name(name: &str, what: &str) -> String {
    format!("{name}: section has a non-UTF-8 {what} name")
}

#[cold]
pub fn uneven_unwind(name: &str) -> anyhow::Error {
    anyhow::anyhow!("{name}: malformed __LD,__compact_unwind section, bad length")
}

#[cold]
pub fn misaligned(name: &str, align: u32, segname: &SectionName, sectname: &SectionName) -> anyhow::Error {
    anyhow::anyhow!("{name}: alignment {align} of section {segname},{sectname} is too large")
}

/// Add the rows of the symbol table.
pub fn read_symbols(
    name: &str,
    data: &[u8],
    table: &SymtabCommand,
    is32: bool,
    symbols: &mut Vec<Nlist64>,
) -> Result<()> {
    let nsyms = table.nsyms as usize;
    let sy = table.symoff as usize;
    let entries = bald_macho_read::symbols(data, sy, nsyms, is32, "symbol table")?;
    symbols.reserve(nsyms);
    for entry in entries {
        let entry = entry?;
        // A resolver returns the function's address; calls and the
        // export must go through a stub that bald does not write.
        if entry.n_desc & bald_macho_types::N_SYMBOL_RESOLVER != 0
            && entry.n_type & (bald_macho_types::N_STAB | bald_macho_types::N_TYPE) == bald_macho_types::N_SECT
        {
            bail!("{name}: symbol resolvers (.symbol_resolver) are not supported");
        }
        symbols.push(entry);
    }
    Ok(())
}

pub enum SymbolFault {
    /// Its name is outside the string table.
    Name,
    Type,
    /// The name that an N_INDR symbol stands for is not in the string table.
    Target,
    Section,
    /// It is outside its section.
    Address,
}

/// What is wrong with a symbol whose name, section or address is not in the
/// file, or whose type is none that a linker knows. `place` gives the address
/// and size of a section, whose number counts from zero.
#[inline]
pub fn symbol_fault(
    sym: &Nlist64,
    strings: usize,
    place: impl FnOnce(usize) -> Option<(u64, u64)>,
) -> Option<SymbolFault> {
    if sym.n_strx as usize >= strings {
        return Some(SymbolFault::Name);
    }
    let kind = sym.n_type_field();
    // N_TYPE values other than UNDF, ABS, INDR, PBUD and SECT are
    // reserved; reading one as undefined would silently mislink.
    if !sym.is_stab() && !matches!(kind, N_UNDF | N_ABS | N_INDR | N_PBUD | N_SECT) {
        return Some(SymbolFault::Type);
    }
    if kind == N_INDR && (sym.n_value == 0 || sym.n_value >= strings as u64) {
        return Some(SymbolFault::Target);
    }
    if kind != N_SECT {
        return None;
    }
    let Some((start, size)) = usize::from(sym.n_sect).checked_sub(1).and_then(place) else {
        return Some(SymbolFault::Section);
    };
    // Output addresses are the placement plus `value - section.addr`; a
    // value outside its section (its end included) would wrap that.
    let inside = match start.checked_add(size) {
        Some(end) => start <= sym.n_value && sym.n_value <= end,
        None => false,
    };
    if inside { None } else { Some(SymbolFault::Address) }
}

#[cold]
pub fn faulty_symbol(name: &str, strings: &[u8], index: usize, sym: &Nlist64, fault: SymbolFault) -> anyhow::Error {
    let what = match fault {
        SymbolFault::Name => format!("name offset {} is outside its string table", sym.n_strx),
        SymbolFault::Type => {
            let rest = &strings[sym.n_strx as usize..];
            let end = memchr::memchr(0, rest).unwrap_or(rest.len());
            let symbol = String::from_utf8_lossy(&rest[..end]);
            format!("({symbol}) has reserved type {:#x}", sym.n_type)
        }
        SymbolFault::Target => {
            return anyhow::anyhow!(
                "{name}: indirect symbol {index} target offset {} is outside its string table",
                sym.n_value
            );
        }
        SymbolFault::Section => return anyhow::anyhow!("{name}: symbol section number {} out of range", sym.n_sect),
        SymbolFault::Address => format!("address {:#x} is outside its section {}", sym.n_value, sym.n_sect),
    };
    anyhow::anyhow!("{name}: symbol {index} {what}")
}

/// The length, first byte and hash of the name of each symbol.
pub struct Names {
    pub lens: Vec<u32>,
    pub starts: Vec<u8>,
    pub hashes: Vec<u64>,
}

/// Every name starts in `strings`, which end with a NUL.
pub fn measure_names(strings: &[u8], symbols: &[Nlist64]) -> Names {
    let mut lens = Vec::with_capacity(symbols.len());
    let mut starts = Vec::with_capacity(symbols.len());
    let hashes = symbols.iter().enumerate().map(|(index, sym)| {
        // The names come in another order than the symbols.
        if let Some(next) = symbols.get(index + 8) {
            prefetch_text(strings.get(next.n_strx as usize..).unwrap_or_default());
        }
        let name = if sym.n_strx == 0 { b"" } else { text_at(strings, sym.n_strx as usize) };
        // LC_SYMTAB's strsize is u32, so every position in its validated
        // string-table slice is representable without another check.
        lens.push(name.len() as u32);
        starts.push(name.first().copied().unwrap_or(0));
        bald_name_table::hash_bytes(name)
    });
    let hashes = hashes.collect();
    Names { lens, starts, hashes }
}

/// The bytes from `start` to the next NUL.
#[inline]
pub fn text_at(strings: &[u8], start: usize) -> &[u8] {
    let rest = &strings[start..];
    &rest[..memchr::memchr(0, rest).unwrap()]
}

/// Bring the first two cache lines of a name into the cache: a mangled one
/// is mostly longer than one.
#[inline]
pub fn prefetch_text(text: &[u8]) {
    bald_parallel_write::prefetch_read(text);
    bald_parallel_write::prefetch_read(text.get(64..).unwrap_or(text));
}
