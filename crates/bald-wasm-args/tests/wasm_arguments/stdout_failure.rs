//! `--help` and `--version` fail cleanly, not with a panic, when stdout
//! cannot be written.
use bald_wasm_args::parse;

const CHILD: &str = "BALD_WASM_ARGS_STDOUT_CHILD";

/// Runs in a child process only: fd 1 points at /dev/full while `parse`
/// writes, and is restored so the test harness can report.
#[cfg(target_os = "linux")]
#[test]
fn child_writes_to_full_stdout() {
    use std::os::fd::AsRawFd;
    let Some(option) = std::env::var_os(CHILD) else { return };
    let option = option.into_string().unwrap();
    let full = std::fs::OpenOptions::new().write(true).open("/dev/full").unwrap();
    // SAFETY: plain descriptor duplication; this child process has no other
    // threads writing to stdout while fd 1 is redirected.
    let saved = unsafe { libc::dup(1) };
    assert!(saved >= 0 && unsafe { libc::dup2(full.as_raw_fd(), 1) } == 1);
    let result = std::panic::catch_unwind(|| parse(&[&option], false).map(|_| ()));
    // SAFETY: as above, restoring the saved descriptor.
    assert!(unsafe { libc::dup2(saved, 1) } == 1 && unsafe { libc::close(saved) } == 0);
    let error = result.expect("no panic").expect_err("writing to /dev/full must fail");
    assert!(format!("{error:#}").contains("cannot write command output"), "{error:#}");
    eprintln!("CHILD-REPORTED-ERROR");
}

#[cfg(target_os = "linux")]
#[test]
fn help_and_version_report_stdout_write_errors() {
    if std::env::var_os(CHILD).is_some() || !std::path::Path::new("/dev/full").exists() {
        return;
    }
    for option in ["--help", "--version"] {
        let output = std::process::Command::new(std::env::current_exe().unwrap())
            .args(["--exact", "stdout_failure::child_writes_to_full_stdout", "--nocapture", "--test-threads=1"])
            .env(CHILD, option)
            .output()
            .unwrap();
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert!(output.status.success() && stderr.contains("CHILD-REPORTED-ERROR"), "{option}: {stderr}");
    }
}
