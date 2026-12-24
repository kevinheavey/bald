#![cfg(target_os = "linux")]
//! `--defsym x=_GLOBAL_OFFSET_TABLE_+0` and `--defsym x=.TOC.+0`: reading a
//! table base makes the linker create the table, as an object's reference
//! does. ld.lld accepts both in every executable and library; GNU ld has its
//! GOT base only beside dynamic sections, and refuses the name without them.
use crate::support::nm_values;
use bald_test_support_base::bald_as;
use bald_test_support_drivers::{CheckedCommand, scratch_dir};
use std::path::Path;
use std::process::Command;

fn assemble(dir: &Path, assembler: &str, body: &str) -> bool {
    if Command::new(assembler).arg("--version").output().is_err() {
        eprintln!("skipping: no {assembler}");
        return false;
    }
    std::fs::write(dir.join("a.s"), format!(".globl _start\n_start: .long 0\n{body}")).unwrap();
    Command::new(assembler).current_dir(dir).args(["a.s", "-o", "a.o"]).checked_output();
    true
}

fn link(dir: &Path, flavor: &str, args: &[&str], defsyms: &[&str]) -> Command {
    let mut link = Command::new(bald_as(dir, flavor));
    link.current_dir(dir).env("BALD_CACHE", "0").args(args).args(defsyms).args(["a.o", "-o", "exe"]);
    link
}

/// `name+0` reads what the plain alias of `name` gets in the same link, and
/// alone creates the table too.
fn agree(dir: &Path, flavor: &str, args: &[&str], name: &str) {
    let expression = format!("--defsym=x={name}+0");
    link(dir, flavor, args, &[&expression]).checked_output();
    link(dir, flavor, args, &[&expression, &format!("--defsym=y={name}")]).checked_output();
    let symbols = nm_values(&dir.join("exe"));
    let value = |wanted: &str| symbols.iter().find(|(name, _)| name == wanted).unwrap().1;
    assert_eq!(value("x"), value("y"), "{name} as {flavor} {args:?}");
    assert_ne!(value("x"), 0, "{name} as {flavor} {args:?}");
}

#[test]
fn expressions_create_the_got() {
    let dir = &scratch_dir();
    for (assembler, emulation, x86) in [
        ("x86_64-linux-gnu-as", "elf_x86_64", true),
        ("riscv64-linux-gnu-as", "elf64lriscv", false),
        ("aarch64-linux-gnu-as", "aarch64linux", false),
        ("arm-linux-gnueabihf-as", "armelf_linux_eabi", false),
    ] {
        if !assemble(dir, assembler, "") {
            continue;
        }
        for mode in [&[][..], &["-pie"], &["-shared"]] {
            let args = [&["-m", emulation], mode].concat();
            agree(dir, "ld.lld", &args, "_GLOBAL_OFFSET_TABLE_");
            if mode.is_empty() || x86 {
                let out = link(dir, "ld.bfd", &args, &["--defsym=x=_GLOBAL_OFFSET_TABLE_+0"]).output().unwrap();
                assert!(!out.status.success(), "ld.bfd {args:?}");
            } else {
                agree(dir, "ld.bfd", &args, "_GLOBAL_OFFSET_TABLE_");
            }
        }
    }
}

#[test]
fn expressions_create_the_toc() {
    let dir = &scratch_dir();
    for body in ["", ".section .toc,\"aw\"\n.quad 5\n"] {
        if !assemble(dir, "powerpc64le-linux-gnu-as", body) {
            return;
        }
        for mode in [&[][..], &["-pie"], &["-shared"]] {
            let args = [&["-m", "elf64lppc"], mode].concat();
            for flavor in ["ld.bfd", "ld.lld"] {
                agree(dir, flavor, &args, ".TOC.");
            }
        }
    }
}
