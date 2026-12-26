#![cfg(all(target_os = "linux", target_arch = "x86_64"))]
//! One object's huge debug or code section is written in shares by several
//! workers. The shares must give the same bytes as one worker writing
//! the section whole in either personality,
//! including words against discarded functions and merged strings.

use bald_test_support_base::bald_bfd_executable;
use bald_test_support_base::elf_core::TestDir;
use bald_test_support_drivers::{CheckedCommand, command_in, uncached_in};
use std::fmt::Write as _;

const FUNCTIONS: usize = 100_000;

/// An object whose `.debug_info` holds two relocations per function: an
/// absolute word naming the function (most are collected) and a 32-bit
/// reference into merged `.debug_str`.
fn source() -> String {
    let mut asm = String::new();
    for index in 0..FUNCTIONS {
        writeln!(asm, ".section .text.f{index},\"ax\",@progbits\n.globl f{index}\nf{index}: ret").unwrap();
    }
    asm.push_str(".section .debug_str,\"MS\",@progbits,1\n");
    for index in 0..FUNCTIONS {
        writeln!(asm, ".Ls{index}: .asciz \"name{}\"", index % 1000).unwrap();
    }
    asm.push_str(".section .debug_info,\"\",@progbits\n");
    for index in 0..FUNCTIONS {
        writeln!(asm, ".quad f{index}\n.long .Ls{index}").unwrap();
    }
    asm.push_str(".text\n.globl _start\n_start: call f0\ncall f99999\nret\n");
    asm
}

fn link(t: &TestDir, personality: &str, threads: &str, gc: bool, output: &str) -> Vec<u8> {
    uncached_in(bald_bfd_executable(), t.dir.path())
        .args([
            "-flavor",
            bald_test_support_drivers::elf_flavor(personality),
            &format!("--threads={threads}"),
            "--no-fork",
        ])
        .args(gc.then_some("--gc-sections"))
        .args(["-o", output, "big.o"])
        .checked_output();
    std::fs::read(t.path(output)).unwrap()
}

#[test]
fn shared_debug_section_matches_one_writer() {
    let Some(t) = TestDir::with_tools(&["gcc"]) else { return };
    t.write("big.s", source());
    command_in("gcc", t.dir.path()).args(["-c", "big.s", "-o", "big.o"]).checked_output();
    // Collected functions take the tombstone paths, live ones the direct word.
    for (personality, gc) in [("gnu", true), ("lld", true), ("gnu", false), ("lld", false)] {
        let whole = link(&t, personality, "1", gc, "whole");
        let shared = link(&t, personality, "8", gc, "shared");
        assert!(whole == shared, "{personality} (gc {gc}): split debug relocation writes differ from one writer");
    }
}

#[test]
fn shared_code_keeps_the_instruction_prefix_at_each_boundary() {
    let Some(t) = TestDir::with_tools(&["gcc"]) else { return };
    // Four groups of 65,536 fields. Each starts with a relaxable GOT
    // load immediately after the previous group's final displacement.
    // One extra field follows a large gap in the last share.
    t.write(
        "big.s",
        r#"
        .text
        .globl _start
        _start:
        .rept 4
            mov f@GOTPCREL(%rip), %r10
            call f
            .rept 32767
                call f
                lea f(%rip), %r11
            .endr
        .endr
        .org 67108864, 0x90
        lea f(%rip), %r10
        mov $60, %eax
        mov $42, %edi
        syscall
        .section .text.f,"ax",@progbits
        .globl f
        f: ret
        .section .note.GNU-stack,"",@progbits
        "#,
    );
    command_in("gcc", t.dir.path())
        .args(["-Wa,-mrelax-relocations=yes", "-c", "big.s", "-o", "big.o"])
        .checked_output();
    for (personality, gc) in [("gnu", true), ("lld", false)] {
        let whole = link(&t, personality, "1", gc, "whole");
        let shared = link(&t, personality, "8", gc, "shared");
        assert!(whole == shared, "{personality}: split code relocation writes differ from one writer");
        assert_eq!(std::process::Command::new(t.path("shared")).status().unwrap().code(), Some(42));
    }
}
