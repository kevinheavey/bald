#![cfg(target_os = "linux")]
//! After GNU's LD -> LE relaxation `%rax` holds the thread pointer, so a
//! `movabsq $x@dtpoff, %rdx` in the sequence must be TP-relative, as
//! DTPOFF32 already was.
use bald_test_support_base::elf_core::TestDir;
use bald_test_support_base::elf_libc::bald_as_ld;
use bald_test_support_drivers::CheckedCommand;
use bald_test_support_drivers::write_fixture;
use std::process::Command;

#[test]
fn dtpoff64_in_relaxed_code_is_thread_pointer_relative() {
    let Some(t) = TestDir::x86_64_quiet() else { return };
    let dir = bald_as_ld(&t);
    write_fixture(
        t.path("a.s"),
        ".text\n.globl getb\ngetb:\n  pushq %rbx\n  leaq tb@tlsld(%rip), %rdi\n  call __tls_get_addr@PLT\n\
         \x20 movabsq $tb@dtpoff, %rdx\n  addq %rdx, %rax\n  popq %rbx\n  ret\n\
         .section .tdata,\"awT\",@progbits\n.align 8\nta: .quad 1\ntb: .quad 2\n.section .note.GNU-stack,\"\",@progbits\n",
    );
    write_fixture(t.path("m.c"), "long *getb(void);\nint main(void) { return (int)*getb(); }\n");
    let exe = t.path("out");
    Command::new("cc")
        .env("BALD_CACHE", "0")
        .arg(format!("-B{}", dir.display()))
        .args(["-fuse-ld=bfd", "-o"])
        .arg(&exe)
        .args([t.path("m.c"), t.path("a.s")])
        .checked_output();
    assert_eq!(Command::new(&exe).status().unwrap().code(), Some(2));
}
