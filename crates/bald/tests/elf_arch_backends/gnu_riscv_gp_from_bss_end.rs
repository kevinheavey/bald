#![cfg(target_os = "linux")]
//! GNU's RISC-V script sets `__global_pointer$` to `MIN(__SDATA_BEGIN__ + 0x800,
//! MAX(__DATA_BEGIN__ + 0x800, __BSS_END__ - 0x800))`, where `__BSS_END__` is
//! word-aligned.
use bald_test_support_drivers::CheckedCommand;
use bald_test_support_elf::elf_harness::bald_ld;
use std::process::Command;

fn symbol(image: &std::path::Path, name: &str) -> u64 {
    let output = Command::new("nm").arg(image).output().unwrap();
    let text = String::from_utf8_lossy(&output.stdout);
    let line = text.lines().find(|line| line.ends_with(&format!(" {name}"))).unwrap_or_else(|| panic!("{text}"));
    u64::from_str_radix(line.split_whitespace().next().unwrap(), 16).unwrap()
}

#[test]
fn gp_is_measured_from_the_aligned_bss_end() {
    if Command::new("riscv64-linux-gnu-as").arg("--version").output().is_err() {
        eprintln!("skipping: riscv64-linux-gnu-as is not available");
        return;
    }
    let dir = tempfile::tempdir().unwrap();
    let path = |name: &str| dir.path().join(name);
    std::fs::write(path("gp.s"), ".globl _start\n_start: ret\n.data\n.space 5001\n").unwrap();
    let status = Command::new("riscv64-linux-gnu-as").input_output(path("gp.s"), path("gp.o")).status().unwrap();
    assert!(status.success());
    bald_ld().args(["-flavor", "ld.bfd"]).input_output(path("gp.o"), path("gp")).checked_output();
    let exe = path("gp");
    let (edata, bss_end) = (symbol(&exe, "_edata"), symbol(&exe, "__BSS_END__"));
    assert_ne!(edata % 8, 0);
    assert_eq!(bss_end, edata.next_multiple_of(8));
    assert_eq!(symbol(&exe, "__global_pointer$"), bss_end - 0x800);
}

/// Without `.data` its start is the next writable section's, `.bss` at the
/// last. Any script beside the default one used to give the image base.
#[test]
fn data_start_without_data_is_the_next_writable_section() {
    for (triple, emulation, name) in [
        ("riscv64-linux-gnu", "elf64lriscv", "__DATA_BEGIN__"),
        ("aarch64-linux-gnu", "aarch64linux", "__data_start"),
        ("arm-linux-gnueabihf", "armelf_linux_eabi", "__data_start"),
    ] {
        if Command::new(format!("{triple}-as")).arg("--version").output().is_err() {
            eprintln!("skipping: no {triple}-as");
            continue;
        }
        let dir = tempfile::tempdir().unwrap();
        let path = |name: &str| dir.path().join(name);
        std::fs::write(path("assign.ld"), "five = 5;\n").unwrap();
        std::fs::write(path("insert.ld"), "SECTIONS { .mine : { *(.mine) } } INSERT AFTER .text;\n").unwrap();
        for section in [".bss", ".section .data1,\"aw\"", ".section .sdata,\"aw\"", ".section .other,\"aw\""] {
            let source = format!(
                ".globl _start\n_start: nop\n.section .note.x,\"\"\n.word {name}\n.weak __global_pointer$\n.word __global_pointer$\n\
                 {section}\n.globl first\nfirst: .space 40\n.bss\n.space 13\n"
            );
            std::fs::write(path("a.s"), source).unwrap();
            Command::new(format!("{triple}-as")).input_output(path("a.s"), path("a.o")).checked_output();
            Command::new(format!("{triple}-objcopy")).arg("--remove-section=.data").arg(path("a.o")).checked_output();
            for script in [&[][..], &["assign.ld"], &["-T", "insert.ld"], &["--defsym=four=4+(_end-_end)"]] {
                let mut link = bald_ld();
                link.current_dir(dir.path()).args(["-flavor", "ld.bfd", "-m", emulation]);
                link.args(["a.o", "-o", "exe"]).args(script).checked_output();
                let start = symbol(&path("exe"), name);
                assert_eq!(start, symbol(&path("exe"), "first"), "{emulation} {section} {script:?}");
                if name == "__DATA_BEGIN__" {
                    // GNU ld's __global_pointer$ never passes that start by more.
                    assert_eq!(symbol(&path("exe"), "__global_pointer$"), start + 0x800, "{section} {script:?}");
                }
            }
        }
    }
}
