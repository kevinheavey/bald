//! Sections of an output that only full links write.

/// Whether a section is one a re-placing patch does not write, though the
/// output has it: not loaded, and neither debug information nor a mark of
/// how the object was built. SystemTap's `.note.stapsdt` holds addresses.
/// `name` may run on past the NUL that ends it.
pub fn uncopied(kind: u32, flags: u64, size: u64, name: &[u8]) -> bool {
    use bald_elf_types::{SHF_ALLOC, SHF_EXCLUDE, SHT_NOBITS, SHT_NOTE, SHT_PROGBITS};
    if flags & (SHF_ALLOC | SHF_EXCLUDE) != 0 || size == 0 || !matches!(kind, SHT_PROGBITS | SHT_NOTE | SHT_NOBITS) {
        return false;
    }
    let name = name.split(|&byte| byte == 0).next().unwrap_or_default();
    !(name.starts_with(b".debug_")
        || name.starts_with(b".zdebug_")
        || matches!(name, b".comment" | b".GCC.command.line" | b".note.GNU-stack"))
}

/// Whether the object `view` shows has such a section.
pub fn any(view: crate::Elf64View<'_>) -> bool {
    view.section_table_bytes().as_chunks::<64>().0.iter().any(|header| {
        let word = |at: usize| u32::from_le_bytes([header[at], header[at + 1], header[at + 2], header[at + 3]]);
        let wide = |at: usize| u64::from(word(at)) | u64::from(word(at + 4)) << 32;
        let name = || view.section_name_table().get(word(0) as usize..).unwrap_or_default();
        uncopied(word(4), wide(8), wide(32), name())
    })
}
