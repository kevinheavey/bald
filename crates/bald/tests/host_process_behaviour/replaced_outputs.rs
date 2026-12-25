//! Existing outputs and side files that GNU ld replaces where Bald failed,
//! found in a seventh CLI audit. These are regression tests for open bugs:
//! each fails until its bug is fixed.
#![cfg(target_os = "linux")]

use bald_test_support_base::bald_as;
use bald_test_support_drivers::{CheckedCommand, command_in};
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
    command_in("llvm-mc", dir.path())
        .args(["-filetype=obj", "-triple=x86_64-linux-gnu", "a.s", "-o", "a.o"])
        .checked_output();
    Some(dir)
}

/// `program` as an ordinary user would run it: as root, under `setpriv`
/// without the capabilities that ignore file permissions. `None` when that
/// cannot be arranged.
fn unprivileged(program: &Path) -> Option<Command> {
    let root = Command::new("id").arg("-u").output().is_ok_and(|out| out.stdout.starts_with(b"0\n"));
    if !root {
        return Some(Command::new(program));
    }
    if Command::new("setpriv").arg("--version").output().is_err() {
        eprintln!("skipping: running as root without setpriv");
        return None;
    }
    let mut command = Command::new("setpriv");
    command.args(["--bounding-set=-dac_override,-dac_read_search,-fowner", "--"]).arg(program);
    Some(command)
}

/// Bald as GNU ld in `dir` with `args`, [`unprivileged`].
fn gnu_ld(dir: &Path, args: &[&str]) -> Option<Output> {
    let mut command = unprivileged(&bald_as(dir, "ld.bfd"))?;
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

/// A link in a directory below one the user cannot search, as after
/// `sudo -u` in a private home directory: GNU ld and LLD write relative
/// outputs there. Bald resolved their absolute names ("cannot resolve parent
/// directory for output file").
#[test]
fn links_in_a_directory_below_an_unsearchable_one() {
    let Some(temporary) = object() else { return };
    let dir = temporary.path();
    let work = dir.join("private/work");
    std::fs::create_dir_all(work.join("out")).unwrap();
    std::fs::copy(dir.join("a.o"), work.join("a.o")).unwrap();
    for personality in ["ld.bfd", "ld.lld"] {
        let Some(mut shell) = unprivileged(Path::new("/bin/sh")) else { return };
        let script = "chmod 0 ..; \"$0\" \"$@\"; status=$?; chmod 755 ..; exit $status";
        shell.current_dir(&work).args(["-c", script]).arg(bald_as(dir, personality));
        let out = shell.args(["a.o", "-o", "out/o", "-Map", "m"]).output().unwrap();
        assert!(out.status.success(), "{personality}: {}", String::from_utf8_lossy(&out.stderr));
        assert!(is_elf(&work.join("out/o")), "{personality}");
        std::fs::remove_file(work.join("out/o")).unwrap();
    }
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

/// An output that another user owns, which this one may write but not
/// replace or date: a link that changes nothing failed ("Operation not
/// permitted").
#[test]
fn an_unchanged_link_keeps_an_output_that_another_user_owns() {
    let Some(temporary) = object() else { return };
    let dir = temporary.path();
    let ro = dir.join("ro");
    std::fs::create_dir(&ro).unwrap();
    std::fs::write(ro.join("o"), "old\n").unwrap();
    if std::os::unix::fs::chown(ro.join("o"), Some(65534), None).is_err() {
        eprintln!("skipping: only root can give a file to another user");
        return;
    }
    std::fs::set_permissions(ro.join("o"), std::fs::Permissions::from_mode(0o777)).unwrap();
    std::fs::set_permissions(&ro, std::fs::Permissions::from_mode(0o555)).unwrap();
    let mut outputs = Vec::new();
    for _ in 0..3 {
        let Some(mut link) = unprivileged(&bald_as(dir, "ld.bfd")) else { break };
        link.current_dir(dir).env("BALD_CACHE", dir.join("cache"));
        outputs.push(link.args(["a.o", "-o", "ro/o", "--no-fork"]).output().unwrap());
    }
    std::fs::set_permissions(&ro, std::fs::Permissions::from_mode(0o755)).unwrap();
    for out in outputs {
        assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
        assert!(is_elf(&ro.join("o")));
    }
}

/// GNU ld writes another user's writable image where it is, a PE image too.
/// Bald could not give that one its mode, and failed ("cannot write ro/a.exe:
/// Operation not permitted").
#[test]
fn gnu_writes_a_pe_image_that_another_user_owns() {
    let Some(temporary) = object() else { return };
    let dir = temporary.path();
    std::fs::write(dir.join("pe.s"), ".globl _start\n_start: ret\n").unwrap();
    command_in("llvm-mc", dir)
        .args(["-filetype=obj", "-triple=x86_64-w64-windows-gnu", "pe.s", "-o", "a.obj"])
        .checked_output();
    let ro = dir.join("ro");
    let image = ro.join("a.exe");
    std::fs::create_dir(&ro).unwrap();
    std::fs::write(&image, "old\n").unwrap();
    if std::os::unix::fs::chown(&image, Some(65534), None).is_err() {
        eprintln!("skipping: only root can give a file to another user");
        return;
    }
    std::fs::set_permissions(&image, std::fs::Permissions::from_mode(0o666)).unwrap();
    std::fs::set_permissions(&ro, std::fs::Permissions::from_mode(0o555)).unwrap();
    let out = gnu_ld(dir, &["-m", "i386pep", "-e", "_start", "a.obj", "-o", "ro/a.exe"]);
    std::fs::set_permissions(&ro, std::fs::Permissions::from_mode(0o755)).unwrap();
    let Some(out) = out else { return };
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    assert!(std::fs::read(&image).unwrap().starts_with(b"MZ"));
    assert_eq!(image.metadata().unwrap().permissions().mode() & 0o777, 0o666);
}
