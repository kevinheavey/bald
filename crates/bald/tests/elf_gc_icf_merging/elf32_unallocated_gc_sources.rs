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
