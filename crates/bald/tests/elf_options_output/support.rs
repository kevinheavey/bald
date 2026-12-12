//! Helpers shared by this binary's modules.
// Most of this binary's modules run only on Linux; elsewhere their
// helpers here go unused.
#![cfg_attr(not(target_os = "linux"), allow(dead_code))]

use bald_test_support_base::bald_bfd_executable;
use bald_test_support_base::elf_core::TestDir;
use bald_test_support_base::elf_tools::{available, clang_object};
use bald_test_support_drivers::{CheckedCommand, llvm_mc_file, uncached};
use std::path::Path;
use std::path::PathBuf;
use std::process::Command;
use std::process::Output;

pub(crate) fn assemble(dir: &Path, name: &str, source: &str) -> PathBuf {
    llvm_mc_file(dir, "x86_64-linux-gnu", &[], name, format!("{source}\n.section .note.GNU-stack,\"\",@progbits\n"))
}

pub(crate) fn bald_as(dir: &Path, name: &str) -> Command {
    let link = bald_test_support_base::bald_as(dir, if name == "ld" || name == "bald" { "ld.bfd" } else { name });
    let mut command = Command::new(link);
    command.env("BALD_CACHE", "0").current_dir(dir);
    command
}

pub(crate) fn have(tool: &str) -> bool {
    let found = available(tool);
    if !found {
        eprintln!("skipping: {tool} missing");
    }
    found
}

pub(crate) fn ok(command: &mut Command, what: &str) -> Output {
    command.checked_as(what)
}

pub(crate) fn run(cmd: &mut Command) -> Output {
    cmd.env("BALD_CACHE", "0").output().expect("spawn")
}

pub(crate) fn runs(tool: &str, probe: &str) -> bool {
    Command::new(tool).arg(probe).output().is_ok_and(|o| o.status.success())
}

pub(crate) fn show(out: &Output) -> String {
    format!("{}{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr))
}

pub(crate) fn tool(name: &str, args: &[&str], image: &Path) -> String {
    let out = Command::new(name).args(args).arg(image).checked_output();
    String::from_utf8(out.stdout).unwrap()
}

pub(crate) fn write(dir: &Path, name: &str, text: &str) -> PathBuf {
    let path = dir.join(name);
    std::fs::create_dir_all(path.parent().unwrap()).unwrap();
    std::fs::write(&path, text).unwrap();
    path
}

pub(crate) fn x86_64(t: &TestDir, name: &str, source: &str) -> PathBuf {
    clang_object(&t.path(name), source, &["-target", "x86_64-linux-gnu"])
}

pub(crate) fn link(t: &TestDir, lld: bool, inputs: &[&Path], flags: &[&str]) -> Output {
    let program = if lld { bald_test_support_base::bald_as(t.dir.path(), "ld.lld") } else { bald_bfd_executable() };
    uncached(program).args(["--no-fork", "-o"]).arg(t.path("image")).args(flags).args(inputs).output().unwrap()
}
