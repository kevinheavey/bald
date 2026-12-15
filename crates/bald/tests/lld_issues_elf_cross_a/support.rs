//! Helpers: build cross-target inputs with LLVM tools inside a [`TestDir`]
//! and inspect the outputs with `llvm-readelf`. Commands run in the test
//! directory, so files are named relative to it.

use bald_test_support_drivers::command_in;
use std::path::Path;
use std::process::{Command, Output};

use bald_test_support_base::elf_core::TestDir;
use bald_test_support_base::elf_tools::tools_available;

/// Can `llvm-mc` assemble for `triple`? Says why when it cannot.
pub fn mc_targets(triple: &str) -> bool {
    if !tools_available(&["llvm-mc", "llvm-readelf", "llvm-objdump"]) {
        return false;
    }
    let ok = Command::new("llvm-mc")
        .args(["-filetype=obj", &format!("-triple={triple}"), "-o", "/dev/null", "/dev/null"])
        .output()
        .is_ok_and(|out| out.status.success());
    if !ok {
        eprintln!("skipping: llvm-mc cannot target {triple}");
    }
    ok
}

/// Can `clang --target=<target>` compile C (and, with `lto`, emit bitcode)?
pub fn clang_targets(target: &str, lto: bool) -> bool {
    if !tools_available(&["clang", "llvm-readelf", "llvm-objdump"]) {
        return false;
    }
    let probe = TestDir::new();
    std::fs::write(probe.path("p.c"), "int f(void) { return 0; }\n").unwrap();
    let ok = command_in("clang", probe.dir.path())
        .args([&format!("--target={target}"), "-c", "p.c", "-o", "p.o"])
        .args(if lto { &["-flto"][..] } else { &[][..] })
        .output()
        .is_ok_and(|out| out.status.success());
    if !ok {
        eprintln!("skipping: clang cannot target {target}");
    }
    ok && (!lto || gold_plugin())
}

/// Whether Bald finds the gold plugin it links ELF bitcode with: macOS's
/// Homebrew LLVM ships none.
pub fn gold_plugin() -> bool {
    let found = bald_test_support_dynamic::elf_dynamic::clang_llvmgold_available();
    if !found {
        eprintln!("skipping: clang has no LLVMgold.so for ELF LTO");
    }
    found
}

pub fn write(t: &TestDir, name: &str, text: &str) {
    std::fs::write(t.path(name), text).unwrap();
}

#[track_caller]
fn run_ok(command: &mut Command, what: &str) -> Output {
    let out = command.output().unwrap_or_else(|error| panic!("{what}: {error}"));
    assert!(out.status.success(), "{what} failed:\n{}", String::from_utf8_lossy(&out.stderr));
    out
}

/// Assemble `source` into `<name>.o` with `llvm-mc`.
#[track_caller]
pub fn mc(t: &TestDir, triple: &str, name: &str, source: &str, extra: &[&str]) -> String {
    write(t, &format!("{name}.s"), source);
    let object = format!("{name}.o");
    run_ok(
        command_in("llvm-mc", t.dir.path()).args(["-filetype=obj", &format!("-triple={triple}")]).args(extra).args([
            &format!("{name}.s"),
            "-o",
            &object,
        ]),
        "llvm-mc",
    );
    object
}

/// Compile `<name>.<ext>` (C, assembly or IR, by `ext`) with `clang -c`.
#[track_caller]
pub fn clang(t: &TestDir, target: &str, file: &str, source: &str, flags: &[&str]) -> String {
    write(t, file, source);
    let object = format!("{}.o", file.rsplit_once('.').map_or(file, |(stem, _)| stem));
    run_ok(
        command_in("clang", t.dir.path())
            .args([&format!("--target={target}"), "-c"])
            .args(flags)
            .args([file, "-o", &object]),
        "clang",
    );
    object
}

/// Run Bald as `ld.lld` in the test directory.
pub fn lld(t: &TestDir, args: &[&str]) -> Output {
    let linker = bald_test_support_base::bald_as(t.dir.path(), "ld.lld");
    command_in(linker, t.dir.path()).args(args).output().unwrap()
}

#[track_caller]
pub fn lld_ok(t: &TestDir, args: &[&str]) -> Output {
    let out = lld(t, args);
    assert!(out.status.success(), "ld.lld {args:?} failed:\n{}", String::from_utf8_lossy(&out.stderr));
    out
}

pub fn stderr(out: &Output) -> String {
    String::from_utf8_lossy(&out.stderr).into_owned()
}

/// The link ended with an ordinary exit status, not a crash.
#[track_caller]
pub fn assert_no_crash(out: &Output, what: &str) {
    let text = stderr(out);
    assert!(matches!(out.status.code(), Some(0 | 1)) && !text.contains("panicked"), "{what}: {:?}\n{text}", out.status);
}

#[track_caller]
pub fn tool(t: &TestDir, program: &str, args: &[&str]) -> String {
    let out = run_ok(command_in(program, t.dir.path()).args(args), program);
    String::from_utf8_lossy(&out.stdout).into_owned()
}

pub fn readelf(t: &TestDir, args: &[&str], file: &str) -> String {
    tool(t, "llvm-readelf", &[args, &["-W", file]].concat())
}

/// A section header row from `llvm-readelf -S`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Section {
    pub index: usize,
    pub name: String,
    pub kind: String,
    pub address: u64,
    pub offset: u64,
    pub size: u64,
}

pub fn sections(t: &TestDir, file: &str) -> Vec<Section> {
    let text = readelf(t, &["-S"], file);
    let mut found = Vec::new();
    for line in text.lines() {
        let Some(rest) = line.trim_start().strip_prefix('[') else { continue };
        let Some((index, rest)) = rest.split_once(']') else { continue };
        let Ok(index) = index.trim().parse() else { continue };
        let columns: Vec<&str> = rest.split_whitespace().collect();
        if columns.len() < 5 || index == 0 {
            continue;
        }
        let hex = |text: &str| u64::from_str_radix(text, 16).unwrap();
        found.push(Section {
            index,
            name: columns[0].to_owned(),
            kind: columns[1].to_owned(),
            address: hex(columns[2]),
            offset: hex(columns[3]),
            size: hex(columns[4]),
        });
    }
    found
}

#[track_caller]
pub fn section(t: &TestDir, file: &str, name: &str) -> Section {
    sections(t, file).into_iter().find(|section| section.name == name).unwrap_or_else(|| panic!("no {name} in {file}"))
}

/// `st_value` of the first `.symtab` symbol called `name`.
pub fn symbol(t: &TestDir, file: &str, name: &str) -> Option<u64> {
    readelf(t, &["-s"], file).lines().find_map(|line| {
        let columns: Vec<&str> = line.split_whitespace().collect();
        (columns.len() >= 8 && columns[7] == name).then(|| u64::from_str_radix(columns[1], 16).unwrap())
    })
}

#[track_caller]
pub fn symbol_value(t: &TestDir, file: &str, name: &str) -> u64 {
    symbol(t, file, name).unwrap_or_else(|| panic!("no symbol {name} in {file}"))
}

/// `(type, vaddr, paddr, filesz, memsz)` of each program header.
pub fn segments(t: &TestDir, file: &str) -> Vec<(String, u64, u64, u64, u64)> {
    readelf(t, &["-l"], file)
        .lines()
        .filter_map(|line| {
            let columns: Vec<&str> = line.split_whitespace().collect();
            let hex = |text: &str| u64::from_str_radix(text.trim_start_matches("0x"), 16).ok();
            if columns.len() < 6 || !columns[1].starts_with("0x") {
                return None;
            }
            Some((columns[0].to_owned(), hex(columns[2])?, hex(columns[3])?, hex(columns[4])?, hex(columns[5])?))
        })
        .collect()
}

/// `len` bytes at virtual address `va`, read through the section holding it.
#[track_caller]
pub fn bytes_at(t: &TestDir, file: &str, va: u64, len: usize) -> Vec<u8> {
    let section = sections(t, file)
        .into_iter()
        .find(|section| {
            section.kind != "NOBITS" && va >= section.address && va + len as u64 <= section.address + section.size
        })
        .unwrap_or_else(|| panic!("{va:#x} is not in a section of {file}"));
    let image = std::fs::read(t.path(file)).unwrap();
    let start = (section.offset + va - section.address) as usize;
    image[start..start + len].to_vec()
}

pub fn file_size(t: &TestDir, file: &str) -> u64 {
    std::fs::metadata(Path::new(&t.path(file))).unwrap().len()
}
