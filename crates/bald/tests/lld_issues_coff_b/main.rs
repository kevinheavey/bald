//! Reproducers from open LLD issues (github.com/llvm/llvm-project) run against Bald: PE/COFF
//! (lld-link and the MinGW `ld.lld -m i386pe*` front end), group b.
#![cfg(not(windows))]

mod inputs_and_options;
mod lto;
mod manifests;
mod sections_and_relocations;
mod symbols;

use bald_test_support_base::bald_as;
use bald_test_support_pe::pe::{P, bald_as_lld_link, has, run, tools};
use std::path::{Path, PathBuf};
use std::process::{Command, Output};

/// Whether the COFF toolchain and every tool in `extra` exist, or a `skipping:` line.
fn available(extra: &[&str]) -> bool {
    if !tools() {
        eprintln!("skipping: clang cannot target COFF or llvm-readobj is missing");
        return false;
    }
    for tool in extra {
        if !has(tool) {
            eprintln!("skipping: {tool} missing");
            return false;
        }
    }
    true
}

/// Bald as `lld-link` in `t`, run in `t`'s directory, with `args`.
fn lld_link(t: &P, args: &[&str]) -> Output {
    bald_as_lld_link(t.dir.path()).current_dir(t.dir.path()).env("BALD_CACHE", "0").args(args).output().unwrap()
}

/// Bald as `ld.lld` (MinGW front end with `-m i386pe*`) in `t`, with `args`.
fn ld_lld(t: &P, args: &[&str]) -> Output {
    Command::new(bald_as(t.dir.path(), "ld.lld"))
        .current_dir(t.dir.path())
        .env("BALD_CACHE", "0")
        .arg("--no-fork")
        .args(args)
        .output()
        .unwrap()
}

/// Panic with stderr unless `output` succeeded.
fn ok(output: &Output) {
    assert!(output.status.success(), "link failed: {}", String::from_utf8_lossy(&output.stderr));
}

fn stderr(output: &Output) -> String {
    String::from_utf8_lossy(&output.stderr).into_owned()
}

/// Assemble `source` for x86-64 MSVC into `<name>.obj`.
fn x64(t: &P, name: &str, source: &str) -> PathBuf {
    t.assemble(name, "x86_64-pc-windows-msvc", source)
}

/// An `entry` that calls `helper`, and an object defining `helper`.
fn entry_and_helper(t: &P) -> (PathBuf, PathBuf) {
    (
        x64(t, "entry", ".text\n.globl entry\nentry: call helper\nret\n"),
        x64(t, "helper", ".text\n.globl helper\nhelper: ret\n"),
    )
}

/// `path` as a string argument.
fn s(path: &Path) -> &str {
    path.to_str().unwrap()
}

/// Freestanding console-link flags writing `out`.
fn console(out: &str) -> [String; 4] {
    ["/entry:entry".into(), "/subsystem:console".into(), "/nodefaultlib".into(), format!("/out:{out}")]
}

/// `console(out)` followed by `rest`, as `&str`s for [`lld_link`].
fn with<'a>(console: &'a [String; 4], rest: &[&'a str]) -> Vec<&'a str> {
    console.iter().map(String::as_str).chain(rest.iter().copied()).collect()
}

/// Run a tool that must succeed.
fn tool(program: &str, args: &[&str]) {
    run(Command::new(program).args(args));
}
