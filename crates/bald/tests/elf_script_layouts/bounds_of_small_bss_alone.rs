#![cfg(target_os = "linux")]
//! The image's bounds when its only writable section is a zero-filled one
//! other than `.bss`. LLVM writes no empty `.data` and `.bss` into an object,
//! as GAS does, and Clang puts small RISC-V variables in `.sbss`. GNU ld has
//! `__bss_start` at the start of such a section and `_end` behind it.
use crate::support::nm_values;
use bald_test_support_base::bald_as;
use bald_test_support_drivers::{CheckedCommand, llvm_mc_file, scratch_dir};
use std::process::Command;

#[test]
fn end_and_bss_start_enclose_a_lone_zero_filled_section() {
    let dir = &scratch_dir();
    for (triple, emulation) in [
        ("x86_64-linux-gnu", "elf_x86_64"),
        ("riscv64-linux-gnu", "elf64lriscv"),
        ("riscv32-linux-gnu", "elf32lriscv"),
        ("aarch64-linux-gnu", "aarch64linux"),
        ("loongarch64-linux-gnu", "elf64loongarch"),
    ] {
        for section in [".sbss", "mybss"] {
            let source = format!(
                ".globl _start\n_start: .long 0\n.section {section},\"aw\",%nobits\n.globl zeros\nzeros: .space 24\n"
            );
            let object = llvm_mc_file(dir, triple, &[], "a.s", &source);
            for mode in [&[][..], &["-z", "separate-code"], &["-z", "noseparate-code"]] {
                let exe = dir.join("exe");
                let mut link = Command::new(bald_as(dir, "ld.bfd"));
                link.current_dir(dir).env("BALD_CACHE", "0").args(["-m", emulation]).args(mode);
                link.arg(&object).arg("-o").arg(&exe).args(["-u", "_end", "-u", "_edata", "-u", "__bss_start"]);
                link.checked_output();
                let symbols = nm_values(&exe);
                let value = |wanted: &str| symbols.iter().find(|(name, _)| name == wanted).unwrap().1;
                let context = format!("{triple} {section} {mode:?}");
                assert_eq!(value("__bss_start"), value("zeros"), "{context}");
                assert_eq!(value("_edata"), value("zeros"), "{context}");
                assert_eq!(value("_end"), (value("zeros") + 24).next_multiple_of(8), "{context}");
            }
        }
    }
}
