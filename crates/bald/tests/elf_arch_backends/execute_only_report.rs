#![cfg(target_os = "linux")]
//! lld's `-z execute-only-report=`: which code input sections lack the
//! purecode flag, how each policy reports them, and on which targets.
use bald_test_support_base::bald_as;
use bald_test_support_base::elf_tools::available;
use bald_test_support_drivers::CheckedCommand;
use bald_test_support_host_tools::skip_unless;
use std::path::Path;
use std::process::Command;

use crate::support::write;
use bald_test_support_lld::{Flavor, reference_lld_path};

/// Code without the flag in several sections, one with it, a mergeable code
/// section (linker-made once merged, so never named), unloaded code and data.
const MIXED: &str = "\t.text
\t.globl _start
_start: ret
\t.section .text.a,\"ax\",%progbits
a: ret
\t.section .text.pc,\"0x20000006\",%progbits
pc: ret
\t.section .text.gc,\"ax\",%progbits
gc: ret
\t.section .xmerge,\"axM\",%progbits,4
\t.word 1
\t.section .xonly,\"x\",%progbits
\tret
\t.section .rodata.x,\"a\",%progbits
\t.word 3
";
const PURE: &str = "\t.section .text,\"0x20000006\",%progbits\n\t.globl p\np: ret\n";
/// Only data, but GNU as still writes an empty `.text` without the flag.
const DATA: &str = "\t.data\n\t.word 1\n";
/// A script that puts non-purecode code in a writable output (never named) and
/// data in a read-only code output (named), in an order of its own.
const SCRIPT: &str = "SECTIONS { .wx : { *(.text.gc) *(.data) } .ro : { *(.rodata.x) *(.text.a) } }\n";

/// The exit status and the report lines, with each linker's prefix removed.
fn report(linker: &Path, dir: &Path, args: &[&str]) -> (bool, Vec<String>) {
    let out = Command::new(linker).current_dir(dir).env("BALD_CACHE", "0").args(args).output().unwrap();
    let lines = String::from_utf8_lossy(&out.stderr)
        .lines()
        .filter(|line| line.contains("execute-only-report"))
        .map(|line| {
            let line = line.trim_start_matches("ld.lld: ").trim_start_matches("bald: ");
            let (severity, text) = line.split_once(": ").unwrap_or(("", line));
            format!("{}: {text}", severity.split('[').next().unwrap())
        })
        .collect();
    (out.status.success(), lines)
}

fn assemble(dir: &Path, assembler: &str, name: &str, source: &str) {
    let src = write(dir, &format!("{name}.s"), source);
    Command::new(assembler).input_output(&src, dir.join(format!("{name}.o"))).checked_output();
}

/// Every policy, `--fatal-warnings`, `--gc-sections`, `-r`, `-shared`, a
/// script and repeated options report what LLD 23 reports, in its order;
/// GNU ld's `ld.bfd` keeps ignoring the keyword with a warning.
#[test]
fn execute_only_report_names_the_code_sections_lld_names() {
    skip_unless!(
        available("aarch64-linux-gnu-as") && available("arm-linux-gnueabihf-as") && available("as"),
        "skipping: needs aarch64-linux-gnu-as, arm-linux-gnueabihf-as and as"
    );
    let lld = reference_lld_path(Flavor::LdLld);
    let dir = tempfile::tempdir().expect("temp dir");
    let dir = dir.path();
    let bald = bald_as(dir, "ld.lld");
    for (name, source) in [("m", MIXED), ("p", PURE), ("e", DATA)] {
        assemble(dir, "aarch64-linux-gnu-as", name, source);
    }
    assemble(dir, "arm-linux-gnueabihf-as", "arm", "\t.globl _start\n_start: bx lr\n");
    assemble(dir, "arm-linux-gnueabihf-as", "armpure", "\t.section .text.y,\"0x20000006\",%progbits\n\tbx lr\n");
    assemble(dir, "as", "x86", "\t.globl _start\n_start: ret\n");
    write(dir, "mixed.lds", SCRIPT);
    let cases: &[&[&str]] = &[
        &["m.o", "p.o", "e.o", "-z", "execute-only-report=error"],
        &["m.o", "p.o", "e.o", "-z", "execute-only-report=warning"],
        &["m.o", "p.o", "e.o", "-z", "execute-only-report=warning", "--fatal-warnings"],
        &["m.o", "p.o", "e.o", "-z", "execute-only-report=none", "--fatal-warnings"],
        &["m.o", "p.o", "e.o", "-z", "execute-only-report=error", "-z", "execute-only-report=none"],
        &["m.o", "p.o", "e.o", "-z", "execute-only-report=none", "-z", "execute-only-report=warning"],
        &["m.o", "p.o", "e.o", "-z", "execute-only-report=warning", "--gc-sections"],
        &["m.o", "p.o", "e.o", "-z", "execute-only-report=warning", "-r"],
        &["m.o", "p.o", "e.o", "-z", "execute-only-report=warning", "-shared"],
        &["m.o", "p.o", "e.o", "-z", "execute-only-report=warning", "-T", "mixed.lds"],
        &["m.o", "-z", "execute-only-report=bogus", "-z", "execute-only-report=none"],
        &["m.o", "-z", "execute-only-report"],
        &["arm.o", "armpure.o", "-z", "execute-only-report=error"],
        &["x86.o", "-z", "execute-only-report=warning"],
        &["x86.o", "-z", "execute-only-report=none", "--fatal-warnings"],
    ];
    let mut problems = Vec::new();
    for args in cases {
        let args = [*args, &["-o", "out"]].concat();
        let (expected, actual) = (report(&lld, dir, &args), report(&bald, dir, &args));
        if expected != actual {
            problems.push(format!("{args:?}\n  lld:  {expected:?}\n  bald: {actual:?}"));
        }
    }
    assert!(problems.is_empty(), "differences from LLD 23:\n{}", problems.join("\n"));
    let gnu = report(&bald_as(dir, "ld.bfd"), dir, &["m.o", "-z", "execute-only-report=error", "-o", "out"]);
    assert_eq!(gnu, (true, vec!["warning: -z execute-only-report=error ignored".to_string()]));
}
