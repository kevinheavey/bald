//! Sections of an output that only full links write.
use bald_elf_types::{
    SHF_ALLOC, SHF_EXCLUDE, SHT_CREL, SHT_GROUP, SHT_LLVM_ADDRSIG, SHT_LLVM_CALL_GRAPH_PROFILE, SHT_NULL, SHT_REL,
    SHT_RELA, SHT_RISCV_ATTRIBUTES, SHT_STRTAB, SHT_SYMTAB, SHT_SYMTAB_SHNDX,
};

/// Whether a section is one a re-placing patch does not write, though the
/// output has it: not loaded, and neither debug information nor a mark of
/// how the object was built. SystemTap's `.note.stapsdt` holds addresses.
/// Nor does a patch act on a type it does not know: `.deplibs` asks the link
/// to read a library, and `.llvm_bb_addr_map` holds addresses too.
/// `name` may run on past the NUL that ends it.
pub fn uncopied(kind: u32, flags: u64, size: u64, name: &[u8]) -> bool {
    if flags & (SHF_ALLOC | SHF_EXCLUDE) != 0 || size == 0 || patched(kind) {
        return false;
    }
    let name = name.split(|&byte| byte == 0).next().unwrap_or_default();
    !(name.starts_with(b".debug_")
        || name.starts_with(b".zdebug_")
        || matches!(name, b".comment" | b".GCC.command.line" | b".note.GNU-stack"))
}

/// Whether `kind` is of a section that a patch reads, rebuilds or rightly ignores (the last two
/// only choose an order or what may fold).
fn patched(kind: u32) -> bool {
    matches!(
        kind,
        SHT_NULL
            | SHT_SYMTAB
            | SHT_STRTAB
            | SHT_RELA
            | SHT_REL
            | SHT_CREL
            | SHT_GROUP
            | SHT_SYMTAB_SHNDX
            | SHT_RISCV_ATTRIBUTES
            | SHT_LLVM_ADDRSIG
            | SHT_LLVM_CALL_GRAPH_PROFILE
    )
}

/// Whether the object `view` shows has such a section.
pub fn any(view: bald_elf64_view::Elf64View<'_>) -> bool {
    view.section_table_bytes().as_chunks::<64>().0.iter().any(|header| {
        let word = |at: usize| u32::from_le_bytes([header[at], header[at + 1], header[at + 2], header[at + 3]]);
        let wide = |at: usize| u64::from(word(at)) | u64::from(word(at + 4)) << 32;
        let name = || view.section_name_table().get(word(0) as usize..).unwrap_or_default();
        uncopied(word(4), wide(8), wide(32), name())
    })
}
