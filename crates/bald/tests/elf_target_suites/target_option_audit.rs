//! Target-specific command-line options that Bald handled differently from
//! GNU ld 2.44 or LLD 23, found in a fourth CLI audit. These are regression
//! tests for open bugs: each fails until its bug is fixed.
#![cfg(target_os = "linux")]

use bald_test_support_base::bald_as;
use std::path::Path;
use std::process::{Command, Output};

fn have_tools() -> bool {
    let found = ["llvm-mc", "llvm-readelf"].iter().all(|tool| Command::new(tool).arg("--version").output().is_ok());
    if !found {
        eprintln!("skipping: llvm-mc or llvm-readelf not installed");
    }
    found
}

fn assemble(dir: &Path, triple: &str, name: &str, source: &str) {
    let src = dir.join(format!("{name}.s"));
    std::fs::write(&src, source).unwrap();
    let out = Command::new("llvm-mc")
        .args(["-filetype=obj", &format!("-triple={triple}")])
        .arg(&src)
        .arg("-o")
        .arg(dir.join(name))
        .output()
        .unwrap();
    assert!(out.status.success(), "llvm-mc: {}", String::from_utf8_lossy(&out.stderr));
}

fn link(dir: &Path, flavor: &str, args: &[&str]) -> Output {
    Command::new(bald_as(dir, flavor)).current_dir(dir).env("BALD_CACHE", "0").args(args).output().unwrap()
}

/// `llvm-readelf -lW` of `dir/name`: the `LOAD` lines.
fn loads(dir: &Path, name: &str) -> Vec<String> {
    let out = Command::new("llvm-readelf").arg("-lW").arg(dir.join(name)).output().unwrap();
    String::from_utf8_lossy(&out.stdout)
        .lines()
        .filter(|line| line.trim_start().starts_with("LOAD"))
        .map(str::to_owned)
        .collect()
}

/// GNU ld's `elf32ppc` (the generic PowerPC emulation) starts text at
/// 0x01800000; only `elf32ppclinux` uses Linux's 0x10000000. Bald used
/// 0x10000000 for both.
#[test]
fn gnu_elf32ppc_text_starts_at_0x1800000() {
    if !have_tools() {
        return;
    }
    let temporary = tempfile::tempdir().unwrap();
    let dir = temporary.path();
    assemble(dir, "powerpc-linux-gnu", "p.o", ".globl _start\n_start: blr\n.data\n.long 1\n");
    let out = link(dir, "ld.bfd", &["-m", "elf32ppc", "p.o", "-o", "out"]);
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    let loads = loads(dir, "out");
    assert!(loads.first().is_some_and(|line| line.contains("0x01800000")), "{loads:#?}");
}

/// Off x86, GNU ld raises the maximum page size to a larger
/// `-z common-page-size`, so every `LOAD` is aligned (and advertised) to it.
/// Bald spaced the segments by it but still wrote the target's default
/// `p_align`.
#[test]
fn gnu_common_page_size_raises_load_alignment_off_x86() {
    if !have_tools() {
        return;
    }
    let temporary = tempfile::tempdir().unwrap();
    let dir = temporary.path();
    for (triple, emulation, source, size) in [
        ("aarch64-linux-gnu", "aarch64linux", ".globl _start\n_start: ret\n.data\n.word 1\n", "0x20000"),
        ("riscv64-linux-gnu", "elf64lriscv", ".globl _start\n_start: ret\n.data\n.word 1\n", "0x4000"),
    ] {
        assemble(dir, triple, "t.o", source);
        let page = format!("common-page-size={size}");
        let out = link(dir, "ld.bfd", &["-m", emulation, "-z", &page, "t.o", "-o", "out"]);
        assert!(out.status.success(), "{triple}: {}", String::from_utf8_lossy(&out.stderr));
        let loads = loads(dir, "out");
        assert!(!loads.is_empty() && loads.iter().all(|line| line.ends_with(size)), "{triple}: {loads:#?}");
    }
}

/// LLD 23's `-z zicfilp-func-sig-report=error` fails a link whose input has
/// no `GNU_PROPERTY_RISCV_FEATURE_1_CFI_LP_FUNC_SIG` property; Bald warned
/// "unknown -z value" and linked.
#[test]
fn lld_zicfilp_func_sig_report_is_enforced() {
    if !have_tools() {
        return;
    }
    let temporary = tempfile::tempdir().unwrap();
    let dir = temporary.path();
    assemble(dir, "riscv64-linux-gnu", "r.o", ".text\n.globl f\n.type f,@function\nf: ret\n");
    let out = link(dir, "ld.lld", &["-shared", "-z", "zicfilp-func-sig-report=error", "r.o", "-o", "out"]);
    assert!(!out.status.success(), "linked: {}", String::from_utf8_lossy(&out.stderr));
}

/// GNU ld on AArch64 records `-z stack-size=N` as a
/// `GNU_PROPERTY_STACK_SIZE` in `.note.gnu.property`, with `PT_NOTE` and
/// `PT_GNU_PROPERTY`, even when no input has a property note. Bald wrote no
/// note.
#[test]
fn gnu_aarch64_stack_size_writes_a_property_note() {
    if !have_tools() {
        return;
    }
    let temporary = tempfile::tempdir().unwrap();
    let dir = temporary.path();
    assemble(dir, "aarch64-linux-gnu", "a.o", ".globl _start\n_start: ret\n");
    let out = link(dir, "ld.bfd", &["-m", "aarch64linux", "a.o", "-z", "stack-size=0x1000", "-o", "out"]);
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    let notes = Command::new("llvm-readelf").args(["-n", "-lW"]).arg(dir.join("out")).output().unwrap();
    let notes = String::from_utf8_lossy(&notes.stdout);
    assert!(notes.contains("stack size: 0x1000") && notes.contains("GNU_PROPERTY"), "{notes}");
}
