#![cfg(all(target_os = "linux", target_arch = "x86_64"))]
//! One object with thousands of sections and many allocated relocations (a
//! Rust fat-LTO crate) has its garbage-collection edges scanned in parallel
//! chunks. The chunks must give the same output as one worker scanning the
//! sections in order, in either personality.

use bald_elf64_view::Elf64View;
use bald_test_support_base::bald_bfd_executable;
use bald_test_support_base::elf_core::TestDir;
use bald_test_support_drivers::{CheckedCommand, command_in, uncached_in};
use std::fmt::Write as _;

const FUNCTIONS: usize = 6000;
const CALLS: usize = 25;

/// Even functions call only even functions and odd only odd, so `_start`
/// keeps the even half alive and collection drops the odd half. Each
/// function has an unwind entry, every 25th has link-order metadata,
/// and one section is retained by flag. Its many sections are also
/// classified in parallel chunks.
fn source() -> String {
    let half = FUNCTIONS / 2;
    let mut asm = String::new();
    for index in 0..FUNCTIONS {
        writeln!(asm, ".section .text.f{index},\"ax\",@progbits\n.globl f{index}\nf{index}:\n.cfi_startproc").unwrap();
        for call in 0..CALLS {
            let target = ((index / 2 + call * 37) % half) * 2 + index % 2;
            writeln!(asm, "call f{target}").unwrap();
        }
        asm.push_str("ret\n.cfi_endproc\n");
        if index % 25 == 0 {
            writeln!(asm, ".section .meta.f{index},\"ao\",@progbits,.text.f{index}\n.quad f{index}").unwrap();
        }
    }
    asm.push_str(".section .text.kept,\"axR\",@progbits\nkept: ret\n");
    asm.push_str(".text\n.globl _start\n_start: call f0\nret\n");
    asm
}

fn link(t: &TestDir, personality: &str, threads: &str, output: &str, extra: &[&str]) -> Vec<u8> {
    uncached_in(bald_bfd_executable(), t.dir.path())
        .args([
            "-flavor",
            bald_test_support_drivers::elf_flavor(personality),
            &format!("--threads={threads}"),
            "--no-fork",
        ])
        .args(extra)
        .args(["--gc-sections", "--eh-frame-hdr", "-o", output, "big.o"])
        .checked_output();
    std::fs::read(t.path(output)).unwrap()
}

#[test]
fn parallel_gc_scan_matches_one_worker() {
    let Some(t) = TestDir::with_tools(&["gcc"]) else { return };
    t.write("big.s", source());
    command_in("gcc", t.dir.path()).args(["-c", "big.s", "-o", "big.o"]).checked_output();
    for personality in ["gnu", "lld"] {
        let whole = link(&t, personality, "1", "whole", &[]);
        let shared = link(&t, personality, "8", "shared", &[]);
        assert!(whole == shared, "{personality}: parallel gc scan output differs from one worker");
    }
}

#[test]
fn dense_targets_keep_absolute_symbol_indices_across_empty_words() {
    let Some(t) = TestDir::with_tools(&["gcc"]) else { return };
    // Two sets of referenced globals, separated by an unreferenced
    // run. Only the references from _start should keep their targets.
    // The local prefix and uneven counts put bits on both sides of
    // word boundaries and leave a short final run.
    const COUNT: usize = 32_771;
    let mut asm = String::from(".text\n.local prefix\nprefix: nop\n");
    for (name, count) in [("lost", COUNT), ("gap", 2 * COUNT), ("kept", COUNT)] {
        writeln!(asm, ".section .{name},\"a\",@progbits").unwrap();
        for i in 0..count {
            writeln!(asm, ".globl {name}_{i}\n{name}_{i}:").unwrap();
        }
        asm.push_str(".byte 42\n");
    }
    asm.push_str(".section .text.unused,\"ax\",@progbits\n");
    for i in 0..COUNT {
        writeln!(asm, ".quad lost_{i}").unwrap();
    }
    asm.push_str(".text\n.globl _start\n_start: ret\n");
    for i in 0..COUNT {
        writeln!(asm, ".quad kept_{i}").unwrap();
    }
    t.write("big.s", asm);
    command_in("gcc", t.dir.path()).args(["-c", "big.s", "-o", "big.o"]).checked_output();
    for personality in ["gnu", "lld"] {
        // --defsym moves GC from the middle of resolution to the end.
        for extra in [&[][..], &["--defsym=absolute=42"]] {
            let whole = link(&t, personality, "1", "whole", extra);
            let shared = link(&t, personality, "8", "shared", extra);
            assert!(whole == shared, "{personality} {extra:?}: parallel target order differs from one worker");
            let view = Elf64View::parse(&shared).unwrap();
            let has = |name| view.sections().any(|s| view.section_name_eq(s, name));
            assert!(has(b".kept"));
            assert!(!has(b".lost") && !has(b".gap"));
        }
    }
}
