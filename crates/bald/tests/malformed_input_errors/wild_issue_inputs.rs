//! Malformed ELF inputs from open Wild linker issues
//! (github.com/wild-linker/wild): Wild panicked on them, Bald must reject them
//! (or link them) cleanly.
#![cfg(all(target_os = "linux", target_arch = "x86_64"))]

use std::path::Path;
use std::process::Command;

fn u16_at(data: &[u8], at: usize) -> usize {
    usize::from(u16::from_le_bytes(data[at..at + 2].try_into().unwrap()))
}

fn u64_at(data: &[u8], at: usize) -> usize {
    usize::try_from(u64::from_le_bytes(data[at..at + 8].try_into().unwrap())).unwrap()
}

/// (name, sh_type, sh_offset, sh_size, sh_link) of each section.
pub(crate) fn sections(data: &[u8]) -> Vec<(String, u32, usize, usize, usize)> {
    let shoff = u64_at(data, 0x28);
    let count = u16_at(data, 0x3c);
    let header = |index: usize| shoff + index * 64;
    let shstrtab = u64_at(data, header(u16_at(data, 0x3e)) + 0x18);
    (0..count)
        .map(|index| {
            let at = header(index);
            let name_offset = shstrtab + u32::from_le_bytes(data[at..at + 4].try_into().unwrap()) as usize;
            let name_end = name_offset + data[name_offset..].iter().position(|&b| b == 0).unwrap();
            let name = String::from_utf8_lossy(&data[name_offset..name_end]).into_owned();
            let kind = u32::from_le_bytes(data[at + 4..at + 8].try_into().unwrap());
            let link = u32::from_le_bytes(data[at + 0x28..at + 0x2c].try_into().unwrap()) as usize;
            (name, kind, u64_at(data, at + 0x18), u64_at(data, at + 0x20), link)
        })
        .collect()
}

pub(crate) fn assemble(dir: &Path, source: &str) -> Vec<u8> {
    let src = dir.join("control.s");
    std::fs::write(&src, source).unwrap();
    let object = dir.join("control.o");
    let out = Command::new("cc").arg("-c").arg(&src).arg("-o").arg(&object).output().unwrap();
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    std::fs::read(object).unwrap()
}

fn link(dir: &Path, name: &str, data: &[u8]) -> std::process::Output {
    let object = dir.join(format!("{name}.o"));
    std::fs::write(&object, data).unwrap();
    Command::new(env!("CARGO_BIN_EXE_bald"))
        .args(["-flavor", "gnu", "--no-fork", "-static", "-e", "_start", "-o"])
        .arg(dir.join(name))
        .arg(&object)
        .env("BALD_CACHE", "0")
        .output()
        .unwrap()
}

#[track_caller]
fn assert_clean_rejection(out: &std::process::Output) {
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert_eq!(out.status.code(), Some(1), "status={:?}\n{stderr}", out.status);
    assert!(!stderr.contains("panicked"), "{stderr}");
}

/// Wild #2994: a defined symbol whose st_shndx (0x7fff) is past the section
/// table made Wild index its sections out of range.
#[test]
fn wild_2994_symbol_section_index_past_the_section_table() {
    let dir = tempfile::tempdir().unwrap();
    let control = assemble(
        dir.path(),
        ".section .text,\"ax\",@progbits\n.globl _start\n_start:\nret\n.section .data,\"aw\",@progbits\n.globl bad_symbol\nbad_symbol:\n.quad 1\n",
    );
    assert!(link(dir.path(), "control", &control).status.success());
    let (_, _, symtab, size, strtab_index) =
        sections(&control).into_iter().find(|section| section.1 == 2).expect("SHT_SYMTAB");
    let strtab = sections(&control)[strtab_index].2;
    let symbol = (symtab..symtab + size)
        .step_by(24)
        .find(|&at| {
            let name = strtab + u32::from_le_bytes(control[at..at + 4].try_into().unwrap()) as usize;
            control[name..].starts_with(b"bad_symbol\0")
        })
        .expect("bad_symbol");
    for index in [0x7fffu16, 0xfeff] {
        let mut trigger = control.clone();
        trigger[symbol + 6..symbol + 8].copy_from_slice(&index.to_le_bytes());
        assert_clean_rejection(&link(dir.path(), "trigger", &trigger));
    }
}

/// Wild #2990: an allocated-section relocation naming symbol 0xffff, past the
/// end of the symbol table, panicked in the symbol database.
#[test]
fn wild_2990_relocation_symbol_index_past_the_symbol_table() {
    let dir = tempfile::tempdir().unwrap();
    let control = assemble(
        dir.path(),
        ".section .text,\"ax\",@progbits\n.globl _start\n_start:\n.quad target\n.section .data,\"aw\",@progbits\n.globl target\ntarget:\n.quad 1\n",
    );
    assert!(link(dir.path(), "control", &control).status.success());
    let (_, _, rela, _, _) =
        sections(&control).into_iter().find(|section| section.0 == ".rela.text").expect(".rela.text");
    let info = rela + 8;
    let kind = u64::from_le_bytes(control[info..info + 8].try_into().unwrap()) & 0xffff_ffff;
    for symbol in [0xffffu64, 0xffff_ffff] {
        let mut trigger = control.clone();
        trigger[info..info + 8].copy_from_slice(&(symbol << 32 | kind).to_le_bytes());
        assert_clean_rejection(&link(dir.path(), "trigger", &trigger));
    }
}
