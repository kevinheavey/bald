#![cfg(target_os = "linux")]
//! `--stats`, `--verbose` and `-y` report on stderr. When nobody reads it
//! any more (a pipe whose reader has gone, as `ld ... 2>&1 | head -1`
//! leaves it), the link still finishes. Bald printed these reports with
//! `eprintln!`, which panics on the failed write: the link died with exit
//! status 101 and wrote no output.
use bald_test_support_base::bald_as;
use bald_test_support_base::elf_core::TestDir;
use std::os::fd::{FromRawFd, OwnedFd};
use std::process::{Command, Stdio};

/// The write end of a pipe whose read end is already closed.
fn closed_pipe() -> OwnedFd {
    let mut fds = [0; 2];
    // SAFETY: `fds` has room for both descriptors pipe2 returns.
    assert_eq!(unsafe { libc::pipe2(fds.as_mut_ptr(), libc::O_CLOEXEC) }, 0);
    // SAFETY: pipe2 succeeded, so both descriptors are open and owned here.
    let (read, write) = unsafe { (OwnedFd::from_raw_fd(fds[0]), OwnedFd::from_raw_fd(fds[1])) };
    drop(read);
    write
}

#[test]
fn reports_to_a_closed_stderr_pipe_do_not_fail_the_link() {
    let Some(mut t) = TestDir::x86_64_quiet() else { return };
    let main = t.compile("main.s", ".globl _start\n_start: ret\n.section .note.GNU-stack,\"\",@progbits\n", &[]);
    let bin = t.path("bin");
    std::fs::create_dir_all(&bin).unwrap();
    for (driver, option) in
        [("ld.lld", "--stats"), ("ld.lld", "--verbose"), ("ld", "--stats"), ("ld", "--verbose"), ("ld.lld", "-y_start")]
    {
        let out = t.path("out");
        let _ = std::fs::remove_file(&out);
        let status = Command::new(bald_as(&bin, driver))
            .arg(option)
            .arg(&main)
            .arg("-o")
            .arg(&out)
            .stdout(Stdio::null())
            .stderr(Stdio::from(closed_pipe()))
            .status()
            .unwrap();
        assert!(status.success(), "{driver} {option} with a closed stderr pipe: {status}");
        assert!(out.is_file(), "{driver} {option} wrote no output");
    }
}
