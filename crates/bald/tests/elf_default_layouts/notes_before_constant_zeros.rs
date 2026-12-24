#![cfg(target_os = "linux")]
//! A read-only section without contents goes behind `.bss` in GNU ld. The notes stay in the read-only data, and `_edata` in
//! front of `.bss`.
use bald_test_support_base::elf_core::TestDir;
use bald_test_support_base::elf_tools::{readelf_stdout, sym_addr};

#[test]
fn notes_stay_in_the_read_only_data() {
    let Some(mut t) = TestDir::x86_64() else { return };
    let source = ".hidden _edata,__bss_start\n.globl _start\n.text\n_start: lea _edata(%rip),%rax; lea __bss_start(%rip),%rbx\n\
        .section .rodata,\"a\"\n.long 1\n.data\n.quad 1\n.bss\n.zero 8\n.section .rozero,\"a\",@nobits\n.zero 64\n\
        .section .note.ABI-tag,\"a\",@note\n.long 4,4,1\n.asciz \"GNU\"\n.long 0\n.section .note.GNU-stack,\"\",@progbits\n";
    t.add_source("a.s", source);
    for kind in ["-static", "-shared"] {
        let out = t.link_ok(&["-flavor", "ld.bfd", kind]);
        let sections = readelf_stdout(&["-SW"], &out);
        let at = |name: &str| sections.find(&format!(" {name} ")).unwrap_or_else(|| panic!("no {name}:\n{sections}"));
        assert!(at(".rodata") < at(".note.ABI-tag") && at(".note.ABI-tag") < at(".data"), "{sections}");
        assert!(at(".bss") < at(".rozero"), "{sections}");
        assert_eq!(sym_addr(&out, "_edata"), sym_addr(&out, "__bss_start"), "{sections}");
    }
}
