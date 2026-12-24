#![cfg(target_os = "linux")]
use crate::support::symbols;
use bald_test_support_base::bald_bfd_executable;
use bald_test_support_base::elf_core::TestDir;
use bald_test_support_drivers::{CheckedCommand, uncached_in};
use bald_test_support_lld::{Flavor, reference_lld};
use std::process::Command;

fn compare(source: &str, flags: &[&str], lld: bool) {
    let t = TestDir::new();
    t.write("input.s", source);
    Command::new("gcc").current_dir(t.dir.path()).args(["-c", "input.s", "-o", "input.o"]).checked_output();
    let mut reference = if lld { reference_lld(Flavor::LdLld) } else { Command::new("ld") };
    reference
        .current_dir(t.dir.path())
        .args(["-Ttext=0x8000000", "input.o", "-o", "ref"])
        .args(flags)
        .checked_as("reference");
    let linker = t.path(if lld { "ld.lld" } else { "ld.bfd" });
    bald_test_support_base::stage_bfd_linker(bald_bfd_executable(), &linker).unwrap();
    uncached_in(linker, t.dir.path()).args(["-Ttext=0x8000000", "input.o", "-o", "out"]).args(flags).checked_output();
    let reference = symbols(&t.path("ref"));
    let actual = symbols(&t.path("out"));
    for name in ["_start", "buf", "data", "_edata", "__bss_start", "_end"] {
        if let Some(expected) = reference.get(name) {
            assert_eq!(actual.get(name), Some(expected), "lld={lld}, flags={flags:?}, symbol={name}");
        }
    }
}
const TEXT: &str = ".text\n.globl _start\n_start: ret\n";
const BSS: &str = ".bss\n.balign 32\n.globl buf\nbuf: .space 64\n";

#[test]
fn gnu_empty_data_moves_real_bss_but_keeps_logical_bounds() {
    let source = format!("{TEXT}.section .rodata\n.byte 1\n{BSS}");
    for flags in [
        vec!["-Tdata=0x20000000"],
        vec!["-Tdata=0x20000003"],
        vec!["-Tdata=0x10000"],
        vec!["--section-start=.data=0x20000000", "-Tbss=0x30000000"],
    ] {
        compare(&source, &flags, false);
    }
}
#[test]
fn empty_readonly_and_data_descriptions_propagate_in_script_order() {
    let bss = format!("{TEXT}{BSS}");
    for flags in [
        vec!["--section-start=.rodata=0x20000000"],
        vec!["--section-start=.rodata=0x10000000", "-Tdata=0x20000000"],
        vec!["-Tdata=0x20000000", "--section-start=.rodata=0x10000000"],
    ] {
        compare(&bss, &flags, false);
    }
    compare(&format!("{TEXT}.data\n.globl data\ndata: .long 3\n{BSS}"), &["--section-start=.rodata=0x20000000"], false);
    compare(TEXT, &["-Tdata=0x20000000"], false);
}
#[test]
fn empty_readonly_placement_keeps_logical_bounds_when_real_bss_moves() {
    let source = format!("{TEXT}{BSS}");
    for address in ["0x20000000", "0x20000003"] {
        let flag = format!("--section-start=.rodata={address}");
        compare(&source, &[&flag], false);
    }
}
#[test]
fn logical_empty_data_end_precedes_alignment_of_a_real_bss() {
    let source = ".text\n.globl _start\n_start: .fill 17,1,0x90\n.section .rodata\n.balign 8\n.byte 1,2,3\n.bss\n.balign 64\n.globl buf\nbuf: .space 64\n";
    for flags in [
        vec!["-z", "separate-code"],
        vec!["-z", "noseparate-code"],
        vec!["-Trodata-segment=0x20000000", "-z", "separate-code"],
        vec!["-Trodata-segment=0x20000000", "-z", "noseparate-code"],
    ] {
        compare(source, &flags, false);
    }
    compare(&format!("{TEXT}{BSS}"), &["-z", "noseparate-code"], false);
    for address in ["0x200000", "0x20000000", "0x20000003"] {
        let segment = format!("-Trodata-segment={address}");
        for mode in ["separate-code", "noseparate-code"] {
            compare(&format!("{TEXT}{BSS}"), &[&segment, "-z", mode], false);
        }
    }
}
#[test]
fn lld_empty_starts_keep_the_reference_output_only_policy() {
    for source in [format!("{TEXT}{BSS}"), format!("{TEXT}.data\n.globl data\ndata: .long 3\n{BSS}")] {
        compare(&source, &["--section-start=.rodata=0x20000000"], true);
        compare(&source, &["-Tdata=0x20000000"], true);
    }
}

/// Startup code clears `[__bss_start, _end)`, so a `.rodata` placed by address
/// must not leave `__bss_start` inside or behind the BSS that follows it.
#[test]
fn placed_real_readonly_data_keeps_the_bounds_around_a_real_bss() {
    let t = TestDir::new();
    let linker = t.path("ld.bfd");
    bald_test_support_base::stage_bfd_linker(bald_bfd_executable(), &linker).unwrap();
    for size in [1, 8, 24] {
        t.write("input.s", format!("{TEXT}.section .rodata\n.zero {size}\n{BSS}"));
        Command::new("gcc").current_dir(t.dir.path()).args(["-c", "input.s", "-o", "input.o"]).checked_output();
        for start in ["--section-start=.rodata=0x20000000", "--section-start=.rodata=0x600000"] {
            for more in [&["--undefined=_edata"][..], &["--defsym=q=__bss_start+0", "--undefined=_edata"]] {
                uncached_in(&linker, t.dir.path())
                    .args([start, "--undefined=__bss_start", "--undefined=_end", "input.o", "-o", "out"])
                    .args(more)
                    .checked_output();
                let at = symbols(&t.path("out"));
                assert_eq!(at["__bss_start"], at["buf"], "{size} {start} {more:?}");
                assert_eq!(at["_end"], at["buf"] + 64, "{size} {start} {more:?}");
                assert!(at["_edata"] <= at["__bss_start"], "{size} {start} {more:?}");
                assert!(at.get("q").is_none_or(|q| *q == at["buf"]), "{size} {start}");
            }
        }
    }
}
