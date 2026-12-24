#![cfg(target_os = "linux")]
//! `--defsym x=__rela_iplt_start+0` and `--defsym x=__exidx_start+0`. GNU ld's
//! default scripts assign these names whether or not the section exists, so an
//! expression can always read them. ld.lld defines both too, and keeps an
//! empty `.ARM.exidx` for the `__exidx` names, so they are never zero.
use crate::support::nm_values;
use bald_test_support_base::bald_as;
use bald_test_support_drivers::{CheckedCommand, scratch_dir};
use std::path::Path;
use std::process::Command;

/// `name+0` and `name`, read in one link.
fn values(dir: &Path, flavor: &str, args: &[&str], name: &str) -> (u64, u64) {
    let exe = dir.join("exe");
    let mut link = Command::new(bald_as(dir, flavor));
    link.current_dir(dir).env("BALD_CACHE", "0").args(args);
    link.args([&format!("--defsym=x={name}+0"), &format!("--defsym=y={name}"), "a.o", "-o"]).arg(&exe);
    link.checked_output();
    let symbols = nm_values(&exe);
    let value = |wanted: &str| symbols.iter().find(|(name, _)| name == wanted).unwrap().1;
    (value("x"), value("y"))
}

#[test]
fn expressions_read_iplt_and_exidx_bounds() {
    let dir = &scratch_dir();
    let rela: &[&str] = &["__rela_iplt_start", "__rela_iplt_end"];
    let arm: &[&str] = &["__rel_iplt_start", "__rel_iplt_end", "__exidx_start", "__exidx_end"];
    let targets = [
        ("x86_64-linux-gnu-as", "elf_x86_64", "call f", rela),
        ("riscv64-linux-gnu-as", "elf64lriscv", "call f", rela),
        ("aarch64-linux-gnu-as", "aarch64linux", "bl f", rela),
        ("arm-linux-gnueabihf-as", "armelf_linux_eabi", "bl f", arm),
    ];
    for (assembler, emulation, call, names) in targets {
        if Command::new(assembler).arg("--version").output().is_err() {
            eprintln!("skipping: no {assembler}");
            continue;
        }
        let ifunc = format!(".type f,%gnu_indirect_function\nf: .long 0\n{call}\n");
        let ifunc = if emulation == "elf_x86_64" { ifunc.replace('%', "@") } else { ifunc };
        let mut bodies = vec!["", ".section .rodata,\"a\"\n.space 5\n", &ifunc];
        if names == arm {
            bodies.push(".fnstart\nnop\n.cantunwind\n.fnend\n");
        }
        for body in bodies {
            std::fs::write(dir.join("a.s"), format!(".globl _start\n_start: .long 0\n{body}")).unwrap();
            Command::new(assembler).current_dir(dir).args(["a.s", "-o", "a.o"]).checked_output();
            for flavor in ["ld.bfd", "ld.lld"] {
                for name in names {
                    let (expression, alias) = values(dir, flavor, &["-m", emulation], name);
                    assert_eq!(expression, alias, "{name} for {emulation} as {flavor} {body:?}");
                    assert_ne!(alias, 0, "{name} for {emulation} as {flavor} {body:?}");
                }
            }
        }
    }
}
