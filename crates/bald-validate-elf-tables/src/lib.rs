//! Decode ELF64 wire records for the validator without calling the linker.
#![forbid(unsafe_code)]

pub mod extended;
pub mod relocations;
use object::{LittleEndian as Le, elf, read::elf::SectionHeader};

pub fn name(table: &[u8], offset: u32) -> Result<&[u8], String> {
    let tail = table.get(offset as usize..).ok_or("name offset outside string table")?;
    let end = tail.iter().position(|&b| b == 0).ok_or("unterminated ELF name")?;
    Ok(&tail[..end])
}

pub fn strings<'a>(table: &[elf::SectionHeader64<Le>], index: usize, data: &'a [u8]) -> Result<&'a [u8], String> {
    let header = table.get(index).filter(|h| h.sh_type(Le) == elf::SHT_STRTAB).ok_or("expected string table")?;
    let bytes = header.data(Le, data).map_err(|e| e.to_string())?;
    if bytes.first() != Some(&0) || bytes.last() != Some(&0) {
        return Err("missing string table sentinel".into());
    }
    Ok(bytes)
}
