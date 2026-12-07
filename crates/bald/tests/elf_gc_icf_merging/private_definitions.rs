#![cfg(not(windows))]
//! Private definitions (`BALD_INTERNAL_PRIVATE_DEFS=1`): a global named
//! nowhere else gets no resolution record, yet links, relocates and is
//! listed in `.symtab` exactly as it would be otherwise.

use bald_test_support_base::bald_bfd_executable;
use bald_test_support_base::elf_core::{TestDir, elf_x86_64_host, output_ok, run};
use bald_test_support_base::elf_tools::readelf_stdout;
use std::process::Command;

/// `.symtab`'s global and weak names with their type, binding and section
/// kind, sorted: the table's order of globals is cosmetic.
fn global_symbols(exe: &std::path::Path) -> Vec<String> {
    let mut symbols: Vec<String> = readelf_stdout(&["-sW"], exe)
        .lines()
        .filter_map(|line| {
            let fields: Vec<&str> = line.split_whitespace().collect();
            (fields.len() == 8 && matches!(fields[4], "GLOBAL" | "WEAK"))
                .then(|| format!("{} {} {} {} {}", fields[7], fields[1], fields[3], fields[4], fields[5]))
        })
        .collect();
    symbols.sort();
    symbols
}

#[test]
fn singleton_globals_relocate_and_stay_in_symtab() {
    if !elf_x86_64_host() {
        eprintln!("skipping: host cannot assemble x86-64 ELF");
        return;
    }
    let mut t = TestDir::new();
    t.compile(
        "start.s",
        ".text\n.globl _start\n_start:\n call compute\n mov %eax,%edi\n mov $60,%eax\n syscall\n",
        &[],
    );
    // `compute` is named by both files; the rest only by their definition.
    t.compile(
        "lib.s",
        ".section .text.compute,\"ax\",@progbits\n.globl compute\n.type compute,@function\ncompute:\n\
         call private_call\n\
         movq private_data@GOTPCREL(%rip),%rcx\n add (%rcx),%eax\n\
         movq private_weak@GOTPCREL(%rip),%rcx\n add (%rcx),%eax\n ret\n\
         .size compute,.-compute\n\
         .section .text.private_call,\"ax\",@progbits\n.globl private_call\n.type private_call,@function\n\
         private_call:\n mov $30,%eax\n ret\n.size private_call,.-private_call\n\
         .section .text.dead,\"ax\",@progbits\n.globl private_dead\n.type private_dead,@function\n\
         private_dead:\n ret\n.size private_dead,.-private_dead\n\
         .section .data.private,\"aw\",@progbits\n.globl private_data\n.hidden private_data\n\
         .type private_data,@object\nprivate_data:\n .long 10\n.size private_data,4\n\
         .section .data.weak,\"aw\",@progbits\n.weak private_weak\n.type private_weak,@object\n\
         private_weak:\n .long 2\n.size private_weak,4\n",
        &[],
    );
    let link = |name: &str, private: bool, threads: &str| {
        let exe = t.path(name);
        let mut command = Command::new(bald_bfd_executable());
        command.env("BALD_CACHE", "0").env_remove("BALD_INTERNAL_PRIVATE_DEFS");
        if private {
            command.env("BALD_INTERNAL_PRIVATE_DEFS", "1");
        }
        output_ok(
            command
                .args(["--no-fork", "--no-incremental", "-static", "--gc-sections", threads, "-o"])
                .arg(&exe)
                .args(&t.objects),
            "link",
        );
        exe
    };
    let control = link("control", false, "--threads=1");
    let expected = global_symbols(&control);
    assert!(expected.iter().any(|line| line.starts_with("private_call ")), "{expected:?}");
    assert!(!expected.iter().any(|line| line.starts_with("private_dead ")), "{expected:?}");
    for threads in ["--threads=1", "--threads=8"] {
        let exe = link(&format!("private{threads}"), true, threads);
        assert_eq!(run(&exe).status.code(), Some(42), "{threads}");
        assert_eq!(global_symbols(&exe), expected, "{threads}");
    }
}
