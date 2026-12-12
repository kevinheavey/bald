//! Existing outputs and side files that GNU ld replaces where Bald failed,
//! found in a seventh CLI audit. These are regression tests for open bugs:
//! each fails until its bug is fixed.
#![cfg(target_os = "linux")]

use bald_test_support_base::bald_as;
use std::os::unix::fs::PermissionsExt;
use std::path::Path;
use std::process::{Command, Output};

/// A temporary directory holding `a.o` (defining `_start`), or `None` when
/// llvm-mc is missing.
fn object() -> Option<tempfile::TempDir> {
    if Command::new("llvm-mc").arg("--version").output().is_err() {
        eprintln!("skipping: llvm-mc not installed");
        return None;
    }
    let dir = tempfile::tempdir().unwrap();
    std::fs::write(dir.path().join("a.s"), ".globl _start\n_start: ret\n.section .note.GNU-stack,\"\",@progbits\n")
        .unwrap();
    let out = Command::new("llvm-mc")
        .current_dir(dir.path())
        .args(["-filetype=obj", "-triple=x86_64-linux-gnu", "a.s", "-o", "a.o"])
        .output()
        .unwrap();
    assert!(out.status.success(), "llvm-mc: {}", String::from_utf8_lossy(&out.stderr));
    Some(dir)
}

/// Bald as GNU ld in `dir` with `args`, as an ordinary user would run it:
/// as root, under `setpriv` without the capabilities that ignore file
/// permissions. `None` when that cannot be arranged.
fn gnu_ld(dir: &Path, args: &[&str]) -> Option<Output> {
    let program = bald_as(dir, "ld.bfd");
    let root = Command::new("id").arg("-u").output().is_ok_and(|out| out.stdout.starts_with(b"0\n"));
    let mut command = if root {
        if Command::new("setpriv").arg("--version").output().is_err() {
            eprintln!("skipping: running as root without setpriv");
            return None;
        }
        let mut command = Command::new("setpriv");
        command.args(["--bounding-set=-dac_override,-dac_read_search,-fowner", "--"]).arg(program);
        command
    } else {
        Command::new(program)
    };
    Some(command.current_dir(dir).env("BALD_INCREMENTAL", "0").args(args).output().unwrap())
}

fn is_elf(path: &Path) -> bool {
    std::fs::read(path).is_ok_and(|bytes| bytes.starts_with(b"\x7fELF"))
}

/// GNU ld opens an existing writable output, or `-Map` file, in place, so
/// it replaces one in a directory it cannot write to. Bald first renamed
/// the old file aside and failed ("cannot replace output file ro/o:
/// Permission denied").
#[test]
fn gnu_replaces_writable_files_in_read_only_directories() {
    let Some(temporary) = object() else { return };
    let dir = temporary.path();
    let ro = dir.join("ro");
    std::fs::create_dir(&ro).unwrap();
    for name in ["o", "m"] {
        std::fs::write(ro.join(name), "old\n").unwrap();
        std::fs::set_permissions(ro.join(name), std::fs::Permissions::from_mode(0o644)).unwrap();
    }
    std::fs::set_permissions(&ro, std::fs::Permissions::from_mode(0o555)).unwrap();
    let out = gnu_ld(dir, &["a.o", "-o", "ro/o", "-Map", "ro/m"]);
    std::fs::set_permissions(&ro, std::fs::Permissions::from_mode(0o755)).unwrap();
    let Some(out) = out else { return };
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    assert!(is_elf(&ro.join("o")));
    assert_ne!(std::fs::read_to_string(ro.join("m")).unwrap(), "old\n");
}

/// An existing output whose name is near `NAME_MAX`: GNU ld replaces it.
/// Bald's rename-aside name (`NAME.bald-old-PID`) was too long ("File name
/// too long").
#[test]
fn gnu_replaces_outputs_with_names_near_the_limit() {
    let Some(temporary) = object() else { return };
    let dir = temporary.path();
    let name = "x".repeat(245);
    std::fs::write(dir.join(&name), "old\n").unwrap();
    let Some(out) = gnu_ld(dir, &["a.o", "-o", &name]) else { return };
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    assert!(is_elf(&dir.join(&name)));
}

/// `-o` naming a symbolic link to a directory: GNU ld replaces the link
/// with the output and leaves the directory alone. Bald followed the link
/// ("cannot open output file dd: Is a directory").
#[test]
fn gnu_replaces_a_symlink_to_a_directory() {
    let Some(temporary) = object() else { return };
    let dir = temporary.path();
    std::fs::create_dir(dir.join("dd")).unwrap();
    std::os::unix::fs::symlink("dd", dir.join("lnk")).unwrap();
    let Some(out) = gnu_ld(dir, &["a.o", "-o", "lnk"]) else { return };
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    assert!(dir.join("lnk").symlink_metadata().unwrap().is_file());
    assert!(is_elf(&dir.join("lnk")));
    assert_eq!(std::fs::read_dir(dir.join("dd")).unwrap().count(), 0);
}
