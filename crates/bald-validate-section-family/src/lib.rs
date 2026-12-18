//! Output families of ordinary input section names, shared by the
//! placement model and the checks that compare contributions by family.
#![forbid(unsafe_code)]

/// Whether `name` is `prefix` or one of its dotted suffixes.
pub fn member(name: &[u8], prefix: &[u8]) -> bool {
    name == prefix || name.strip_prefix(prefix).is_some_and(|s| s.starts_with(b"."))
}

/// Text families accepted by both GNU and LLD, in GNU script order.
/// LLD and ICF need the same membership without sorting by this rank.
pub fn special_text_rank(name: &[u8]) -> Option<usize> {
    [b".text.unlikely".as_slice(), b".text.exit", b".text.startup", b".text.hot", b".text.cold"]
        .iter()
        .position(|prefix| member(name, prefix))
}

// A suffix changes the input identity, never its output permissions.
// Reject special ordering classes before computing placement.
pub fn family(name: &[u8]) -> Option<&'static [u8]> {
    match name {
        b".debug_gdb_scripts" => return Some(b".debug_gdb_scripts"),
        bald_validate_elf::properties::CRASHPAD => return Some(bald_validate_elf::properties::CRASHPAD),
        bald_validate_elf::properties::TOOLKIT => return Some(bald_validate_elf::properties::TOOLKIT),
        b".note.ABI-tag" => return Some(b".note.ABI-tag"),
        b".stapsdt.base" => return Some(b".stapsdt.base"),
        b".note.stapsdt" => return Some(b".note.stapsdt"),
        b".init" => return Some(b".init"),
        b".fini" => return Some(b".fini"),
        _ if name.starts_with(b".data.rel.local.DW.ref.") => return Some(b".data"),
        _ => {}
    }
    for base in [b".text".as_slice(), b".rodata", b".gcc_except_table", b".data.rel.ro", b".data", b".bss"] {
        if name == base {
            return Some(base);
        }
        if let Some(suffix) = name.strip_prefix(base).and_then(|n| n.strip_prefix(b".")) {
            let first = suffix.split(|&b| b == b'.').next()?;
            if first.is_empty() && !suffix.starts_with(b".L")
                || base == b".text"
                    && matches!(first, b"hot" | b"unlikely" | b"startup" | b"exit" | b"sorted" | b"cold")
                || base == b".data" && matches!(first, b"rel" | b"relro")
            {
                return None;
            }
            return Some(base);
        }
    }
    None
}
