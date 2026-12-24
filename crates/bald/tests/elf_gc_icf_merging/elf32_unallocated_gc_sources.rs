//! An ELF32 object's non-allocated link-order and note sections are GC
//! sources whose REL relocations stay in their input form until applied;
//! their edges still need room in the object's edge table. Both modes link
//! such an i386 object with `--gc-sections`, as GNU ld and ld.lld do.

use bald_test_support_host_tools::asm_links::AsmLinks;

#[test]
fn elf32_unallocated_gc_sources_with_relocations_link_under_gc_sections() {
    let t = AsmLinks::new();
    let object = t.obj_for(
        "meta",
        "i386-linux-gnu",
        &[],
        ".text\n.globl _start\n_start: ret\n\
         .section .text.foo,\"ax\",@progbits\n.globl foo\nfoo: ret\n\
         .section .meta,\"o\",@progbits,.text.foo\n.long foo\n.long _start\n\
         .section .note.x,\"\",@note\n.long _start\n",
    );
    for (flavor, emulation) in [("ld.lld", &[][..]), ("ld.bfd", &["-m", "elf_i386"][..])] {
        t.link_ok(&t.bald(flavor), &[emulation, &["--gc-sections", &object]].concat());
        assert!(t.symbol("_start").len() > 1);
    }
}

/// GNU ld keeps what a note names, even with a relocation of type 0 that writes
/// nothing. For a local symbol Bald once refused the link instead. LLD's notes
/// keep nothing.
#[test]
fn a_none_relocation_in_a_note_keeps_its_section() {
    let Some(t) = AsmLinks::ready(&["clang"], true) else { return };
    for (name, binding) in [("local", ""), ("global", ".globl kept\n")] {
        let object = t.obj(
            name,
            &format!(
                ".text\n.globl _start\n_start: ret\n.section .data.kept,\"aw\",@progbits\n{binding}kept: .quad 42\n\
                 .section .note.x,\"\",@note\n.reloc 0, R_X86_64_NONE, kept\n.quad 0\n"
            ),
        );
        for (linkers, keeps) in t.pairs().iter().zip([true, false]) {
            for linker in linkers {
                t.link_ok(linker, &["--gc-sections", &object]);
                assert_eq!(t.has_symbol("kept"), keeps, "{name} {}", linker.display());
            }
        }
    }
}
