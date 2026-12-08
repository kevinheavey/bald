//! Malformed or unusual ELF inputs from open Mold linker issues
//! (github.com/rui314/mold): Mold crashed on them, Bald must link them or
//! reject them cleanly.
#![cfg(all(target_os = "linux", target_arch = "x86_64"))]

use std::path::Path;
use std::process::Command;

use crate::wild_issue_inputs::{assemble, sections};

/// An object whose only STT_SECTION symbol (for `.gone`) has st_shndx
/// SHN_ABS, as `objcopy -R` leaves one. `.rela.ref` names it if
/// `referenced`, otherwise `_start`.
fn absolute_section_symbol_object(dir: &Path, referenced: bool) -> std::path::PathBuf {
    let mut object = assemble(
        dir,
        ".text\n.globl _start\n_start:\nmov $60,%eax\nxor %edi,%edi\nsyscall\n\
         .section .gone,\"a\",@progbits\ngone:\n.quad 1\n\
         .section .ref,\"a\",@progbits\n.quad gone\n",
    );
    let all = sections(&object);
    let (_, _, symtab, size, strtab_index) = all.iter().find(|section| section.1 == 2).cloned().expect("SHT_SYMTAB");
    let strtab = all[strtab_index].2;
    let symbols: Vec<usize> = (symtab..symtab + size).step_by(24).collect();
    let section_symbol = *symbols.iter().find(|&&at| object[at + 4] & 0xf == 3).expect("STT_SECTION .gone");
    let start = symbols
        .iter()
        .position(|&at| {
            let name = strtab + u32::from_le_bytes(object[at..at + 4].try_into().unwrap()) as usize;
            object[name..].starts_with(b"_start\0")
        })
        .expect("_start");
    object[section_symbol + 6..section_symbol + 8].copy_from_slice(&0xfff1u16.to_le_bytes());
    if !referenced {
        let (_, _, rela, _, _) = all.iter().find(|section| section.0 == ".rela.ref").cloned().expect(".rela.ref");
        let info = rela + 8;
        let kind = u64::from_le_bytes(object[info..info + 8].try_into().unwrap()) & 0xffff_ffff;
        let symbol = u64::try_from(start).unwrap();
        object[info..info + 8].copy_from_slice(&(symbol << 32 | kind).to_le_bytes());
    }
    let path = dir.join(if referenced { "absref.o" } else { "abs.o" });
    std::fs::write(&path, object).unwrap();
    path
}

/// Bald run as `flavor` (`ld.bfd` or `ld.lld`).
fn bald(flavor: &str) -> Command {
    let mut command = Command::new(env!("CARGO_BIN_EXE_bald"));
    command.args(["-flavor", flavor, "--no-fork"]).env("BALD_CACHE", "0");
    command
}

#[track_caller]
fn bald_ok(command: &mut Command) {
    let out = command.output().unwrap();
    assert!(out.status.success(), "{command:?}: {}", String::from_utf8_lossy(&out.stderr));
}

/// Mold #1741 and #1543: a local STT_SECTION symbol in SHN_ABS, which
/// `objcopy -R` leaves behind (glibc's libc_pic.a, Ruby's libruby.o), made
/// Mold panic. GNU ld and LLD take it as an absolute local: normal and `-r`
/// links of such an object succeed, and the outputs run.
#[test]
fn mold_1741_1543_absolute_section_symbol_links() {
    let dir = tempfile::tempdir().unwrap();
    let object = absolute_section_symbol_object(dir.path(), false);
    let (program, partial, relinked) = (dir.path().join("abs"), dir.path().join("abs-r.o"), dir.path().join("abs2"));
    for flavor in ["ld.bfd", "ld.lld"] {
        bald_ok(bald(flavor).args(["-static", "-e", "_start", "-o"]).arg(&program).arg(&object));
        bald_ok(bald(flavor).args(["-r", "-o"]).arg(&partial).arg(&object));
        bald_ok(bald(flavor).args(["-static", "-e", "_start", "-o"]).arg(&relinked).arg(&partial));
        for image in [&program, &relinked] {
            assert_eq!(Command::new(image).status().unwrap().code(), Some(0), "{flavor}: {}", image.display());
        }
    }
}
