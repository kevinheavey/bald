use crate::absolute_symbol_relocations::bald;
use crate::lld_link_fixture::ARCHES;
use crate::lld_link_fixture::Fixture;

/// LLD-style layouts may merge zero fill into `.data`'s virtual tail.
#[test]
fn subpage_alignment_keeps_raw_file_offsets_equal_to_rvas() {
    let Some(f) = Fixture::with_tools(&[]) else { return };
    for arch in ARCHES {
        let prefix = arch.prefix();
        let object = f.cc(
            &format!("low-{}", arch.name()),
            &format!(
                ".text\n.globl {prefix}entry\n{prefix}entry:ret\n.data\n{} {prefix}entry\n.bss\n.space 0x2000\n",
                arch.word()
            ),
            arch,
        );
        let image = bald(&f, "low", &[&object], &["/align:512", "/filealign:512"]);
        for section in image.sections.iter().filter(|s| s.raw != 0) {
            assert_eq!(section.offset, section.rva, "{arch:?} {}", String::from_utf8_lossy(&section.name));
        }
        let reloc = image.find(b".reloc").unwrap().rva as usize;
        let start = match image.find(b".bss") {
            Some(bss) => bss.rva as usize,
            None => image.find(b".data").unwrap().rva as usize + arch.width(),
        };
        assert!(image.data[start..reloc].iter().all(|&b| b == 0), "{arch:?}");
    }
}

/// Zero fill pushes the debug RVA beyond the last file-backed byte. With a
/// larger file alignment, DWARF must still start at the raw end of .reloc.
#[test]
fn debug_data_after_relocations_uses_the_file_cursor() {
    let Some(f) = Fixture::with_tools(&[]) else { return };
    for arch in ARCHES {
        let object = f.entry(
            arch,
            &format!(
                ".data\n{} {}entry\n.bss\n.space 0x2000\n.section .debug_info,\"dr\"\n.long 0x11223344\n",
                arch.word(),
                arch.prefix()
            ),
        );
        let image = bald(&f, "debug", &[&object], &["/align:256", "/filealign:512", "/debug:dwarf", "/incremental:no"]);
        let reloc = image.find(b".reloc").unwrap();
        let debug = image.sections.last().unwrap();
        assert_ne!(debug.rva, debug.offset, "{arch:?}");
        assert_eq!(debug.offset, reloc.offset + reloc.raw, "{arch:?}");
        assert_eq!(image.u32(debug.rva), 0x1122_3344, "{arch:?}");
    }
}
