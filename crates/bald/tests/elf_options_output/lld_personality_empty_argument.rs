#![cfg(target_os = "linux")]
//! ld.lld skips an empty command-line argument (`gcc -Wl,` passes one);
//! GNU ld looks for a file with an empty name and fails. Under
//! `ld.lld` bald failed like GNU ld.
use bald_test_support_base::elf_core::TestDir;

#[test]
fn empty_arguments_are_skipped_in_lld_mode() {
    let Some(mut t) = TestDir::x86_64_quiet() else { return };
    t.compile("t.s", ".globl _start\n_start: ret\n.section .note.GNU-stack,\"\",@progbits\n", &[]);
    t.link_ok(&["-flavor", "ld.lld", ""]);
    let (_, output) = t.link(&["-flavor", "ld.bfd", ""]);
    assert!(!output.status.success());
}
