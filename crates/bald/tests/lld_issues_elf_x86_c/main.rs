//! Reproducers from open LLD issues (github.com/llvm/llvm-project), run
//! against Bald's `ld.lld` personality to check whether it shares each bug.
//! Each test names the issue it comes from; tests Bald still fails are
//! ignored with the reason.

#![cfg(not(windows))]

use bald_test_support_base::bald_as;
use bald_test_support_base::elf_core::{TestDir, elf_x86_64_host, output_ok};
use bald_test_support_base::elf_tools::tools_available;
use bald_test_support_drivers::write_fixture;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};

mod crel;
mod diagnostics;
mod layout;
mod malformed;
mod unwind;

/// Bald running as `ld.lld`.
fn lld(t: &TestDir) -> PathBuf {
    bald_as(t.dir.path(), "ld.lld")
}

/// Can the host build and run x86-64 Linux code with every tool in `tools`?
/// Says why when it cannot, so the test skips visibly.
fn host_has(tools: &[&str]) -> bool {
    if !elf_x86_64_host() {
        eprintln!("skipping: host cannot assemble/run x86-64 Linux ELF");
        return false;
    }
    tools_available(tools)
}

fn write(t: &TestDir, name: &str, text: &str) -> PathBuf {
    write_fixture(t.path(name), text)
}

/// Run `program args` inside the test directory, requiring success.
fn tool(t: &TestDir, program: &str, args: &[&str]) -> Output {
    output_ok(Command::new(program).args(args).current_dir(t.dir.path()), program)
}

/// Assemble x86-64 `source` with llvm-mc into `<name>.o`.
fn mc(t: &TestDir, name: &str, source: &str) -> String {
    write(t, &format!("{name}.s"), source);
    let object = format!("{name}.o");
    tool(t, "llvm-mc", &["-filetype=obj", "-triple=x86_64-linux-gnu", &format!("{name}.s"), "-o", &object]);
    object
}

/// Turn the YAML description `text` into `<name>.o` with yaml2obj.
fn yaml(t: &TestDir, name: &str, text: &str) -> String {
    write(t, &format!("{name}.yaml"), text);
    let object = format!("{name}.o");
    tool(t, "yaml2obj", &[&format!("{name}.yaml"), "-o", &object]);
    object
}

/// Run Bald as `ld.lld` with `args` inside the test directory.
fn link(t: &TestDir, args: &[&str]) -> Output {
    Command::new(lld(t)).args(args).current_dir(t.dir.path()).output().unwrap()
}

fn link_ok(t: &TestDir, args: &[&str]) -> Output {
    let out = link(t, args);
    assert!(out.status.success(), "ld.lld {args:?}:\n{}", stderr(&out));
    out
}

fn stderr(out: &Output) -> String {
    String::from_utf8_lossy(&out.stderr).into_owned()
}

/// The link failed cleanly (status 1, no crash) and its diagnostic names
/// every one of `needles`.
#[track_caller]
fn assert_diagnosed(out: &Output, needles: &[&str]) {
    let text = stderr(out);
    assert_eq!(out.status.code(), Some(1), "expected a clean error, got {:?}:\n{text}", out.status);
    assert!(!text.contains("panicked"), "{text}");
    for needle in needles {
        assert!(text.contains(needle), "diagnostic does not mention {needle:?}:\n{text}");
    }
}

fn readelf(t: &TestDir, args: &[&str], file: &str) -> String {
    let mut all = args.to_vec();
    all.push(file);
    String::from_utf8_lossy(&tool(t, "readelf", &all).stdout).into_owned()
}

/// One section header of an ELF64 little-endian file.
struct Section {
    name: String,
    kind: u32,
    addr: u64,
    offset: u64,
    size: u64,
    entsize: u64,
}

fn u16_at(bytes: &[u8], at: usize) -> u16 {
    u16::from_le_bytes(bytes[at..at + 2].try_into().unwrap())
}
fn u32_at(bytes: &[u8], at: usize) -> u32 {
    u32::from_le_bytes(bytes[at..at + 4].try_into().unwrap())
}
fn u64_at(bytes: &[u8], at: usize) -> u64 {
    u64::from_le_bytes(bytes[at..at + 8].try_into().unwrap())
}

/// The bytes and section headers of an ELF64 little-endian file.
fn sections(path: &Path) -> (Vec<u8>, Vec<Section>) {
    let bytes = std::fs::read(path).unwrap();
    let shoff = u64_at(&bytes, 0x28) as usize;
    let shnum = u16_at(&bytes, 0x3c) as usize;
    let shstrndx = u16_at(&bytes, 0x3e) as usize;
    let header = |index: usize| shoff + index * 64;
    let strings = u64_at(&bytes, header(shstrndx) + 24) as usize;
    let list = (0..shnum)
        .map(|index| {
            let at = header(index);
            let name_at = strings + u32_at(&bytes, at) as usize;
            let end = bytes[name_at..].iter().position(|&b| b == 0).unwrap();
            Section {
                name: String::from_utf8_lossy(&bytes[name_at..name_at + end]).into_owned(),
                kind: u32_at(&bytes, at + 4),
                addr: u64_at(&bytes, at + 16),
                offset: u64_at(&bytes, at + 24),
                size: u64_at(&bytes, at + 32),
                entsize: u64_at(&bytes, at + 56),
            }
        })
        .collect();
    (bytes, list)
}
