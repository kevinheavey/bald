//! Extended section numbering for large x86-64 ET_REL inputs. Keep
//! section indices intact so groups, symbols and relocations agree.
use object::{
    LittleEndian as Le, elf,
    read::elf::{FileHeader, SectionHeader},
};

type Header = elf::SectionHeader64<Le>;
const FIRST: usize = elf::SHN_LORESERVE as usize;

// A real section in a large input (including an SHT_GROUP header) can
// have index SHN_ABS. Keep absolute FILE metadata out of the section
// index space. Even an extended section count is at most u32::MAX.
pub const EXTENDED_FILE: usize = usize::MAX;

/// Only the extended section count and section-name index may use
/// the null header. Neither field contributes file contents or edges.
pub fn names(header: &elf::FileHeader64<Le>, headers: &[Header]) -> Result<usize, String> {
    let null = headers.first().ok_or("missing null section")?;
    let mut expected = [0; 64];
    if header.e_shnum(Le) == 0 {
        if !(FIRST..=u32::MAX as usize).contains(&headers.len()) {
            return Err("invalid extended section count".into());
        }
        expected[32..40].copy_from_slice(&(headers.len() as u64).to_le_bytes());
    }
    let index = match header.e_shstrndx(Le) {
        elf::SHN_XINDEX if null.sh_link(Le) as usize >= FIRST => {
            expected[40..44].copy_from_slice(&null.sh_link(Le).to_le_bytes());
            null.sh_link(Le) as usize
        }
        n if n < elf::SHN_LORESERVE => usize::from(n),
        _ => return Err("invalid section name index".into()),
    };
    if object::pod::bytes_of(null) != expected {
        return Err("invalid null section".into());
    }
    Ok(index)
}

/// Exactly one 32-bit index per symbol, including the null symbol.
/// Ordinary (and special) st_shndx rows must have zero in the side table.
pub fn indices<'a>(headers: &[Header], data: &'a [u8]) -> Result<&'a [[u8; 4]], String> {
    if headers.len() < FIRST {
        return Ok(&[]);
    }
    let mut side = headers.iter().filter(|h| h.sh_type(Le) == elf::SHT_SYMTAB_SHNDX);
    let Some(table) = side.next() else { return Ok(&[]) };
    let symbols = headers
        .get(table.sh_link(Le) as usize)
        .filter(|h| h.sh_type(Le) == elf::SHT_SYMTAB)
        .ok_or("extended indices require a symbol table")?;
    if side.next().is_some()
        || table.sh_entsize(Le) != 4
        || table.sh_addralign(Le) != 4
        || table.sh_flags(Le) != 0
        || table.sh_info(Le) != 0
        || table.sh_addr(Le) != 0
        || !table.sh_size(Le).is_multiple_of(4)
        || table.sh_size(Le).checked_mul(6) != Some(symbols.sh_size(Le))
    {
        return Err("invalid extended symbol index table".into());
    }
    Ok(table.data(Le, data).map_err(|e| e.to_string())?.as_chunks::<4>().0)
}

pub fn section(row: &elf::Sym64<Le>, index: usize, count: usize, side: &[[u8; 4]]) -> Result<Option<usize>, String> {
    let raw = row.st_shndx.get(Le);
    let extra = side.get(index).copied().map_or(0, u32::from_le_bytes) as usize;
    let section = match (raw, extra) {
        (elf::SHN_XINDEX, n) if n >= FIRST && n < count && row.st_type() != elf::STT_FILE => n,
        (n, 0) if n < elf::SHN_LORESERVE && usize::from(n) < count => usize::from(n),
        (elf::SHN_ABS | elf::SHN_COMMON, 0) if count < FIRST => usize::from(raw),
        // No ordinary ABS or COMMON definitions in the extended profile.
        // A local FILE label is metadata, never a relocation target.
        (elf::SHN_ABS, 0)
            if (row.st_bind(), row.st_type(), row.st_value.get(Le), row.st_size.get(Le))
                == (elf::STB_LOCAL, elf::STT_FILE, 0, 0) =>
        {
            EXTENDED_FILE
        }
        (elf::SHN_ABS | elf::SHN_COMMON, 0) => return Ok(None),
        _ => return Err(format!("invalid section on symbol {index}")),
    };
    Ok(Some(section))
}
