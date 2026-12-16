//! The weak-definition call stubs a Mach-O output image already holds.
#![forbid(unsafe_code)]
use bald_binary_read::read_u32_le;
use bald_macho_incr_image::image::OutputImage;
use bald_macho_types::S_SYMBOL_STUBS;
use std::fs::File;

/// Recover existing weak-definition call stubs from their indirect symbols.
/// These slots are dyld metadata, independent of changed input atom bytes.
pub fn read(image: &OutputImage, file: &File) -> Option<Vec<(Vec<u8>, u64)>> {
    let mut stubs = Vec::new();
    if !image.sections.iter().any(|s| s.flags & 0xff == S_SYMBOL_STUBS) {
        return Some(stubs);
    }
    let symtab = &image.symtab;
    let symbols = OutputImage::read_at(file, u64::from(symtab.symoff), (symtab.nsyms as usize).checked_mul(16)?)?;
    let strings = OutputImage::read_at(file, u64::from(symtab.stroff), symtab.strsize as usize)?;
    let indirect = OutputImage::read_at(
        file,
        u64::from(image.dysymtab.indirect_offset),
        (image.dysymtab.indirect_count as usize).checked_mul(4)?,
    )?;
    for section in image.sections.iter().filter(|s| s.flags & 0xff == S_SYMBOL_STUBS) {
        let width = u64::from(section.reserved2);
        if width == 0 || !section.size.is_multiple_of(width) {
            return None;
        }
        for index in 0..section.size / width {
            let entry = u64::from(section.reserved1).checked_add(index)?;
            let symbol = read_u32_le(&indirect, usize::try_from(entry.checked_mul(4)?).ok()?)?;
            if symbol & 0xc0000000 != 0 {
                continue;
            }
            let at = (symbol as usize).checked_mul(16)?;
            let row = symbols.get(at..at.checked_add(16)?)?;
            if row[4] & 0xf != 0xf || u16::from_le_bytes(row[6..8].try_into().ok()?) & 0x80 == 0 {
                continue;
            }
            let name = strings.get(read_u32_le(row, 0)? as usize..)?;
            let end = name.iter().position(|&byte| byte == 0)?;
            stubs.push((name[..end].to_vec(), section.addr.checked_add(index.checked_mul(width)?)?));
        }
    }
    Some(stubs)
}
