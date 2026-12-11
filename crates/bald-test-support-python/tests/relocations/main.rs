#![cfg(unix)]

use std::ffi::{OsStr, OsString};
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::time::Duration;

use bald_test_support_drivers::output_with_timeout;

mod coff;
mod coff_sources;
mod macho;
mod macho_sources;

fn workspace() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn linker() -> PathBuf {
    let path = std::env::var_os("BALD_TEST_LINKER")
        .map(PathBuf::from)
        .unwrap_or_else(|| workspace().join("target/debug/bald"));
    path.canonicalize().unwrap_or_else(|err| panic!("Bald linker {}: {err}", path.display()))
}

fn output(command: &mut Command) -> Output {
    let (out, timed_out) = output_with_timeout(command, Duration::from_secs(90));
    assert!(!timed_out, "{command:?} timed out");
    out
}

fn stdout(command: &mut Command) -> String {
    let out = output(command);
    assert!(
        out.status.success(),
        "{command:?}: {}\n{}{}",
        out.status,
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr),
    );
    String::from_utf8(out.stdout).unwrap()
}

fn available(program: &OsStr) -> bool {
    Command::new(program).arg("--version").output().is_ok()
}

fn llvm_tool(variable: &str, name: &str) -> OsString {
    std::env::var_os(variable)
        .unwrap_or_else(|| if available(OsStr::new(name)) { name.into() } else { format!("{name}-18").into() })
}

fn sources(root: &Path, sources: &[(&str, &str)]) {
    for (name, text) in sources {
        fs::write(root.join(name), text).unwrap();
    }
}

fn verify(format: &str, image: &Path, map: &Path, objdump: &OsStr, readobj: Option<&OsStr>) -> Output {
    let mut python = bald_test_support_python::command();
    python
        .arg(workspace().join(format!("scripts/verify-{format}-relocs.py")))
        .arg(image)
        .arg(map)
        .env("LLVM_OBJDUMP", objdump);
    if let Some(readobj) = readobj {
        python.env("LLVM_READOBJ", readobj);
    }
    output(&mut python)
}

fn assert_checked(out: &Output, tag: &str, minimum: usize) {
    let log = String::from_utf8_lossy(&out.stdout);
    let count: usize = log
        .lines()
        .filter(|line| line.trim().ends_with(" ok"))
        .map(|line| line.split_whitespace().next().unwrap().parse::<usize>().unwrap())
        .sum();
    assert!(
        out.status.success() && count >= minimum,
        "{tag}: checked {count} relocations (required {minimum})\n{log}{}",
        String::from_utf8_lossy(&out.stderr)
    );
}
