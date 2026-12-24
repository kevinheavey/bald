#![cfg(target_os = "linux")]
//! Records of unloaded `.stab` and `.stabstr` sections lie next to each
//! other, whatever their alignment. A program may use the names for loaded
//! data, whose alignment GNU ld 2.42 and LLD 18 keep.
use bald_test_support_base::elf_core::{TestDir, run};

#[test]
fn loaded_stab_sections_keep_their_alignment() {
    let Some(mut t) = TestDir::x86_64() else { return };
    let object = t.add_source(
        "e.s",
        ".text\n.globl _start\n_start: lea x(%rip),%rdi\nlea y(%rip),%rsi\nor %rsi,%rdi\nand $31,%edi\n\
         mov $60,%eax\nsyscall\n.section .foo,\"a\",@progbits\n.byte 1\n\
         .section .xtab,\"a\",@progbits\n.balign 64\nx: .quad 1\n\
         .section .xtabstr,\"a\",@3\n.balign 32\ny: .asciz \"text\"\n.section .note.GNU-stack,\"\",@progbits\n",
    );
    // The assembler has its own use for the real names.
    let mut bytes = std::fs::read(&object).unwrap();
    let places: Vec<usize> = (0..bytes.len() - 5).filter(|&at| bytes[at..].starts_with(b".xtab")).collect();
    assert!(!places.is_empty());
    for at in places {
        bytes[at + 1] = b's';
    }
    std::fs::write(&object, bytes).unwrap();
    for personality in ["ld.bfd", "ld.lld"] {
        let exe = t.link_ok(&["-flavor", personality]);
        assert_eq!(run(&exe).status.code(), Some(0), "{personality}");
    }
}
