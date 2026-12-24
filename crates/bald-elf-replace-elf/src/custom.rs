//! Sections with a name of the program's own.

use bald_elf_types::{SHF_EXECINSTR, SHF_LINK_ORDER, SHF_MERGE, SHT_NOTE, SHT_PREINIT_ARRAY};

/// What compilers and linkers name loaded sections, or start their names
/// with before a dot. `.interp` is not among them: the loader finds it by its
/// place, which a program header gives.
const STANDARD: [&[u8]; 48] = [
    b".text",
    b".ltext",
    b".rodata",
    b".lrodata",
    b".srodata",
    b".data",
    b".ldata",
    b".sdata",
    b".bss",
    b".lbss",
    b".sbss",
    b".dynbss",
    b".dynsbss",
    b".tdata",
    b".tbss",
    b".persistent",
    b".noinit",
    b".eh_frame",
    b".eh_frame_hdr",
    b".gcc_except_table",
    b".sframe",
    b".init_array",
    b".fini_array",
    b".preinit_array",
    b".init",
    b".fini",
    b".ctors",
    b".dtors",
    b".note",
    b".gnu",
    b".debug_gdb_scripts",
    b".hash",
    b".dynsym",
    b".dynstr",
    b".dynamic",
    b".rela",
    b".rel",
    b".relr",
    b".plt",
    b".iplt",
    b".got",
    b".igot",
    b".relro_padding",
    b".tm_clone_table",
    b".jcr",
    b".riscv",
    b".toc",
    // Where patches put what they move.
    b".bald",
];

/// Whether a loaded section `name` is a table of the program's own (`.cmds`):
/// one whose objects may bound it with a first and a last entry, as a linker
/// script or `__start_` and `__stop_` would, so each part has its place among
/// the others. Code is no table, and one whose equal entries the link merges
/// has no such places. `-fdata-sections` makes `.data.NAME` and
/// `.rodata.NAME` the compiler's.
pub fn is_custom(name: &[u8], flags: u64) -> bool {
    flags & (SHF_MERGE | SHF_EXECINSTR) == 0
        && !name.is_empty()
        && !STANDARD
            .iter()
            .any(|&standard| name.strip_prefix(standard).is_some_and(|rest| rest.is_empty() || rest.starts_with(b".")))
}

/// Whether each part of the loaded output section `name` has its place among
/// the others: a table that runs or is read in order, or one that its name
/// bounds.
pub fn by_place(name: &[u8], section: &crate::Section) -> bool {
    matches!(section.kind, SHT_PREINIT_ARRAY | SHT_NOTE)
        || [&b".ctors"[..], b".dtors", b".init", b".fini"].iter().any(|&start| name.starts_with(start))
        || section.flags & SHF_LINK_ORDER != 0
        || bald_elf_types::is_c_identifier(name)
        || is_custom(name, section.flags)
}

#[cfg(test)]
mod tests {
    use super::{SHF_EXECINSTR, SHF_MERGE, is_custom};

    #[test]
    fn compiler_sections_are_not_custom() {
        for name in [&b".text"[..], b".text.unlikely.f", b".data.rel.ro.x", b".rodata.str1.1", b".got.plt", b".bss.b"] {
            assert!(!is_custom(name, 0), "{}", name.escape_ascii());
        }
        for name in [&b".cmds"[..], b".interp", b".mytab", b".textual", b"set_x", b".database.x"] {
            assert!(is_custom(name, 0), "{}", name.escape_ascii());
        }
    }

    /// Every function a patch moves is in `.bald.text`: were that ordered,
    /// no second edit of one would patch.
    #[test]
    fn code_and_the_areas_of_patches_are_not_custom() {
        for name in [&b".bald.data"[..], b".bald.rodata"] {
            assert!(!is_custom(name, 0), "{}", name.escape_ascii());
        }
        assert!(!is_custom(b".fast", SHF_EXECINSTR));
        assert!(!is_custom(b".names", SHF_MERGE));
    }
}
