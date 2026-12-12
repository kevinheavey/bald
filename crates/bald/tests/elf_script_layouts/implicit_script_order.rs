//! Implicit linker scripts (scripts given as plain inputs) combined with
//! each other and with `-T`/`-dT`, found in a sixth CLI audit against GNU ld
//! 2.44 and LLD 23. These are regression tests for open bugs: each fails
//! until its bug is fixed.
#![cfg(target_os = "linux")]

use bald_test_support_base::{bald_as, bald_executable};
use bald_test_support_host_tools::skip_unless;
use std::collections::HashMap;
use std::path::Path;
use std::process::Command;

fn have_tools() -> bool {
    let found = ["llvm-mc", "llvm-nm", "llvm-readelf"]
        .iter()
        .all(|tool| Command::new(tool).arg("--version").output().is_ok_and(|out| out.status.success()));
    if !found {
        eprintln!("skipping: llvm-mc, llvm-nm or llvm-readelf not installed");
    }
    found
}

fn assemble(dir: &Path, name: &str, source: &str) {
    let src = dir.join(format!("{name}.s"));
    std::fs::write(&src, source).unwrap();
    let out = Command::new("llvm-mc")
        .args(["-filetype=obj", "-triple=x86_64-linux-gnu"])
        .arg(&src)
        .arg("-o")
        .arg(dir.join(name))
        .output()
        .unwrap();
    assert!(out.status.success(), "llvm-mc: {}", String::from_utf8_lossy(&out.stderr));
}

/// Runs Bald as `flavor`; a plain `ld` is a symlink, the automatic ELF
/// driver with LLD semantics (`bald_as` stages `ld` as GNU ld).
fn link(dir: &Path, flavor: &str, args: &[&str]) {
    let program = if flavor == "ld" {
        let program = dir.join("ld");
        if !program.exists() {
            std::os::unix::fs::symlink(bald_executable(), &program).unwrap();
        }
        program
    } else {
        bald_as(dir, flavor)
    };
    let out = Command::new(program)
        .current_dir(dir)
        .env("BALD_INCREMENTAL", "0")
        .args(args)
        .args(["-o", "out"])
        .output()
        .unwrap();
    assert!(out.status.success(), "{flavor} {args:?}: {}", String::from_utf8_lossy(&out.stderr));
}

fn symbols(dir: &Path) -> HashMap<String, u64> {
    let out = Command::new("llvm-nm").arg(dir.join("out")).output().unwrap();
    String::from_utf8_lossy(&out.stdout)
        .lines()
        .filter_map(|line| {
            let mut fields = line.split_whitespace();
            let value = u64::from_str_radix(fields.next()?, 16).ok()?;
            Some((fields.nth(1)?.to_owned(), value))
        })
        .collect()
}

fn entry(dir: &Path) -> u64 {
    let out = Command::new("llvm-readelf").arg("-h").arg(dir.join("out")).output().unwrap();
    let text = String::from_utf8_lossy(&out.stdout);
    let line = text.lines().find(|line| line.contains("Entry point address")).unwrap();
    u64::from_str_radix(line.rsplit("0x").next().unwrap().trim(), 16).unwrap()
}

/// GNU ld augments its default script with every implicit script that has
/// SECTIONS, one after another, so `.rodata`, `.data` and `.bss` keep their
/// default order and `__bss_start`, `_edata` and `_end` mark them. A second
/// such script made Bald treat the first as an explicit `-T` layout: `.bss`
/// came first, `.rodata` went into a writable segment, and with an empty
/// second script `.text` landed after `.bss`.
#[test]
fn gnu_second_implicit_sections_script_keeps_the_default_layout() {
    skip_unless!(have_tools());
    let temporary = tempfile::tempdir().unwrap();
    let dir = temporary.path();
    assemble(
        dir,
        "run.o",
        ".globl _start\n.text\n_start: movq bss_v(%rip),%rdi; addq ro_v(%rip),%rdi; addq data_v(%rip),%rdi\n\
         movl $60,%eax; syscall\n.section .rodata,\"a\"\nro_v: .quad 1\n.data\ndata_v: .quad 2\n\
         .bss\nbss_v: .quad 0\n.section .note.GNU-stack,\"\",@progbits\n",
    );
    std::fs::write(dir.join("t1.ld"), "SECTIONS { .text : { *(.text) } }\n").unwrap();
    std::fs::write(dir.join("t2.ld"), "SECTIONS { .rodata : { *(.rodata) } }\n").unwrap();
    std::fs::write(dir.join("o2.ld"), "SECTIONS { .foo : { *(.nothing) } }\n").unwrap();
    for scripts in [["t1.ld", "t2.ld"], ["t1.ld", "o2.ld"], ["t1.ld", "t1.ld"]] {
        link(dir, "ld.bfd", &["run.o", scripts[0], scripts[1]]);
        let symbols = symbols(dir);
        let value = |name: &str| symbols.get(name).copied().unwrap_or_else(|| panic!("{scripts:?}: no {name}"));
        let order = ["_start", "ro_v", "data_v", "_edata", "bss_v", "_end"].map(value);
        assert!(order.is_sorted() && order[4] < order[5], "{scripts:?}: {symbols:#?}");
        assert_eq!(value("__bss_start"), value("bss_v"), "{scripts:?}: {symbols:#?}");
    }
}

/// LLD reads implicit scripts and `-T` scripts in command-line order and
/// keeps the first ENTRY; `-dT` scripts are read after every input. Bald
/// read every implicit script after `-T`/`-dT`, so `en2.ld -T en.ld` and
/// `-dT en.ld en2.ld` took `en.ld`'s ENTRY.
#[test]
fn lld_implicit_script_entry_before_t_script_wins() {
    skip_unless!(have_tools());
    let temporary = tempfile::tempdir().unwrap();
    let dir = temporary.path();
    assemble(
        dir,
        "a.o",
        ".globl _start\n_start: call foo\nret\n.globl foo\nfoo: ret\n.data\n.globl dat\ndat: .quad 2\n",
    );
    std::fs::write(dir.join("en.ld"), "ENTRY(foo)\n").unwrap();
    std::fs::write(dir.join("en2.ld"), "ENTRY(dat)\n").unwrap();
    for flavor in ["ld.lld", "ld"] {
        for args in [
            &["a.o", "en2.ld", "-T", "en.ld"][..],
            &["a.o", "-dT", "en.ld", "en2.ld"],
            &["a.o", "en2.ld", "-dT", "en.ld"],
        ] {
            link(dir, flavor, args);
            assert_eq!(entry(dir), symbols(dir)["dat"], "{flavor} {args:?}");
        }
    }
}
