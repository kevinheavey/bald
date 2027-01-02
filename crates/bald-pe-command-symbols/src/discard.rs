//! Discard named sections before their definitions enter archive resolution.
use bald_coff::CoffObject;
use bald_coff_types::{IMAGE_SCN_LNK_COMDAT, IMAGE_SCN_LNK_REMOVE, IMAGE_SYM_CLASS_EXTERNAL};
use std::collections::BTreeSet;

/// `member`: whether the object comes from an archive.
pub fn rewrite(data: &[u8], names: &BTreeSet<String>, member: bool) -> Option<Vec<u8>> {
    if names.is_empty() {
        return None;
    }
    let object = CoffObject::parse("<discard-section>", data).ok()?;
    let dropped: Vec<_> = (0..object.sections.len())
        .map(|index| std::str::from_utf8(object.section_name_at(index)).is_ok_and(|name| names.contains(name)))
        .collect();
    if !dropped.iter().any(|&drop| drop) {
        return None;
    }
    let big = data.get(..4)? == [0, 0, 255, 255];
    let header = if big { 56 } else { 20 + usize::from(object.header.size_of_optional_header) };
    let size = if big { 20 } else { 18 };
    let mut out = data.to_vec();
    for (index, &drop) in dropped.iter().enumerate() {
        if drop {
            let at = header + index * 40 + 36;
            let flags = (object.sections[index].characteristics | IMAGE_SCN_LNK_REMOVE) & !IMAGE_SCN_LNK_COMDAT;
            out.get_mut(at..at + 4)?.copy_from_slice(&flags.to_le_bytes());
        }
    }
    let mut referenced = vec![false; object.symbols.len()];
    for section in 0..object.sections.len() {
        for reloc in object.relocs(section) {
            if let Some(used) = referenced.get_mut(reloc.symbol.index()) {
                *used = true;
            }
        }
    }
    for (index, symbol) in object.symbols.iter().enumerate() {
        if symbol.storage_class == IMAGE_SYM_CLASS_EXTERNAL
            && symbol.section_number > 0
            && dropped.get(symbol.section_number as usize - 1) == Some(&true)
        {
            let at = object.header.pointer_to_symbol_table as usize + index * size;
            // As in lld-link, a definition that nothing here uses leaves no
            // undefined symbol in a COMDAT or an archive member. One of
            // another object does.
            let comdat =
                object.sections[symbol.section_number as usize - 1].characteristics & IMAGE_SCN_LNK_COMDAT != 0;
            if !referenced[index] && (comdat || member) {
                *out.get_mut(at + if big { 18 } else { 16 })? = 0;
            }
            out.get_mut(at + 8..at + 12)?.fill(0);
            out.get_mut(at + 12..at + if big { 16 } else { 14 })?.fill(0);
        }
    }
    Some(out)
}
