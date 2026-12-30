//! The names that stand for the base address of a PE image and for other
//! header fields.

/// Header-relative names are strong linker definitions, including weak uses.
pub fn is_symbol(name: &[u8]) -> bool {
    matches!(name, b"__ImageBase" | b"___ImageBase" | b"__image_base__")
}

/// Whether `name` is an alias of the image base, by at most `limit` steps of `target`.
///
/// Header addresses have no output section and therefore no Def entry. Only
/// otherwise unresolved /INCLUDE roots need this bounded alias walk.
pub fn is_alias<'a>(mut name: &'a [u8], limit: usize, target: impl Fn(&'a [u8]) -> Option<&'a [u8]>) -> bool {
    for _ in 0..=limit {
        if name == b"__ImageBase" {
            return true;
        }
        let Some(next) = target(name) else { break };
        name = next;
    }
    false
}

/// GNU ld defines these before it reads any file, so it never asks a library
/// for one. A file's definition gives way, but `--defsym` counts.
pub fn gnu_header_names(i386: bool) -> impl Iterator<Item = &'static [u8]> {
    let base: &[u8] = if i386 { b"___ImageBase" } else { b"__ImageBase" };
    [base, b"__image_base__"].into_iter().chain(GNU_SETTINGS)
}

const GNU_SETTINGS: [&[u8]; 16] = [
    b"__dll__",
    b"__dll_characteristics__",
    b"__file_alignment__",
    b"__section_alignment__",
    b"__loader_flags__",
    b"__major_image_version__",
    b"__minor_image_version__",
    b"__major_os_version__",
    b"__minor_os_version__",
    b"__major_subsystem_version__",
    b"__minor_subsystem_version__",
    b"__subsystem__",
    b"__size_of_stack_reserve__",
    b"__size_of_stack_commit__",
    b"__size_of_heap_reserve__",
    b"__size_of_heap_commit__",
];
