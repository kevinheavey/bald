//! Freeze the compiler's invocation before it removes intermediate objects.
//! Run the resulting executable and replay from the saved bytes.
use bald_validate_capture::{Replay, replay};
use std::env;
use std::ffi::OsStr;
use std::fs;
use std::os::unix::fs::{PermissionsExt, symlink};
use std::process::Command;

#[allow(dead_code)]
pub fn link(cc: impl AsRef<OsStr>, driver: &str, source: &str, extra: &[&str], expected: &[u8]) -> Replay {
    link_with_input(cc, driver, source, extra, b"", expected)
}

pub fn link_with_input(
    cc: impl AsRef<OsStr>,
    driver: &str,
    source: &str,
    extra: &[&str],
    input: &[u8],
    expected: &[u8],
) -> Replay {
    let tmp = cache_tempdir();
    let dir = tmp.path();
    let saved = capture(dir, cc, driver, source, extra);
    let stdin = dir.join("stdin");
    fs::write(&stdin, input).unwrap();
    let result = Command::new(dir.join("app")).stdin(fs::File::open(stdin).unwrap()).output().unwrap();
    assert!(result.status.success());
    assert_eq!(result.stdout, expected);

    saved
}

pub fn compiler(dir: &std::path::Path, cc: impl AsRef<OsStr>, driver: &str) -> Command {
    let linker = format!("ld.{driver}");
    let tool = dir.join(&linker);
    symlink(fs::canonicalize(env::var_os("BALD_INTERNAL_TEST_GC_LINKER").unwrap()).unwrap(), &tool).unwrap();
    let snapshot = fs::canonicalize(env::var_os("BALD_INTERNAL_TEST_SNAPSHOT").unwrap()).unwrap();
    let shim = dir.join("shim");
    fs::create_dir(&shim).unwrap();
    let ld = shim.join(linker);
    fs::write(&ld, "#!/bin/sh\nexec \"$SNAPSHOT\" run frozen \"$DRIVER\" \"$@\" >pin\n").unwrap();
    fs::set_permissions(&ld, fs::Permissions::from_mode(0o755)).unwrap();
    let mut cmd = Command::new(cc);
    cmd.current_dir(dir).env("SNAPSHOT", snapshot).env("DRIVER", tool);
    cmd
}

pub fn capture(dir: &std::path::Path, cc: impl AsRef<OsStr>, driver: &str, source: &str, extra: &[&str]) -> Replay {
    fs::write(dir.join("main.c"), source).unwrap();
    let flags = if extra.contains(&"-Wl,--incremental") { "-Wl,--no-fork" } else { "-Wl,--no-incremental,--no-fork" };
    let status = compiler(dir, cc, driver)
        .arg("-B")
        .arg(dir.join("shim"))
        .arg(format!("-fuse-ld={driver}"))
        .args(["-O2", flags, "main.c", "-o", "app"])
        .args(extra)
        .status()
        .unwrap();
    assert!(status.success());
    let pin = fs::read_to_string(dir.join("pin")).unwrap();
    let saved = replay(&dir.join("frozen"), pin.trim()).unwrap();

    assert_eq!(saved.image, fs::read(dir.join("app")).unwrap());
    saved
}

/// A temporary directory marked as a cache (`CACHEDIR.TAG`), as Cargo marks
/// `target/`. Links that run without HOME keep their default relink cache
/// beside the output only there, and incremental edits need it.
#[allow(dead_code)]
pub fn cache_tempdir() -> tempfile::TempDir {
    let dir = tempfile::tempdir().unwrap();
    std::fs::write(dir.path().join("CACHEDIR.TAG"), "Signature: 8a477f597d28d172789f06886806bc55\n").unwrap();
    dir
}
