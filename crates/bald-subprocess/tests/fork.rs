//! Forking as a link process does: from `main`, where a test harness would
//! have threads of its own, which `fork_early_exit` declines to fork beside.

#[cfg(unix)]
fn main() {
    use std::os::unix::process::CommandExt as _;
    // cargo nextest lists a binary's tests (`--list`), then runs each by name:
    // this harness is one test.
    if std::env::args().any(|arg| arg == "--list") {
        if !std::env::args().any(|arg| arg == "--ignored") {
            println!("main: test");
        }
        return;
    }
    const CHILD: &str = "BALD_TEST_FORK_EARLY_EXIT_CHILD";
    let out = std::path::Path::new("/nonexistent/out");
    match std::env::var(CHILD).as_deref() {
        // The forked link process fails without notifying: the parent
        // exits with its status.
        Ok("alone") => {
            if bald_subprocess::fork_early_exit(out).is_some() {
                bald_process_lifetime::unix::exit_now(3);
            }
            std::process::exit(5);
        }
        // A failure during teardown comes after the parent has been released.
        Ok("success") => {
            let fd = bald_subprocess::fork_early_exit(out).unwrap();
            bald_subprocess::notify_parent(fd).unwrap();
            std::process::exit(3);
        }
        // After the release a build rewrites an input still mapped here.
        #[cfg(target_os = "linux")]
        Ok("rewritten") => {
            bald_output_stage::cleanup::remove_working_files_on_interrupt();
            let fd = bald_subprocess::fork_early_exit(out).unwrap();
            let path = std::env::temp_dir().join(format!("bald-fork-input-{}", std::process::id()));
            let file = std::fs::File::options().read(true).write(true).create_new(true).open(&path).unwrap();
            std::fs::remove_file(path).unwrap();
            file.set_len(4096).unwrap();
            // SAFETY: a fresh read-only mapping of an open file.
            let input = unsafe {
                let (read, shared) = (libc::PROT_READ, libc::MAP_SHARED);
                libc::mmap(std::ptr::null_mut(), 4096, read, shared, std::os::fd::AsRawFd::as_raw_fd(&file), 0)
            };
            assert_ne!(input, libc::MAP_FAILED);
            bald_subprocess::notify_parent(fd).unwrap();
            file.set_len(0).unwrap();
            // SAFETY: the address is mapped; the read faults on purpose.
            std::hint::black_box(unsafe { input.cast::<u8>().read_volatile() });
            std::process::exit(5);
        }
        // Dropping the writer without reporting success still leaves the
        // parent responsible for reaping this child.
        Ok("drop") => {
            drop(bald_subprocess::fork_early_exit(out).unwrap());
            std::process::exit(19);
        }
        // A process forked from the link outlives it and keeps the pipe:
        // here until the test closes its end of standard input.
        #[cfg(target_os = "linux")]
        Ok("held") => {
            let _done = bald_subprocess::fork_early_exit(out).unwrap();
            // SAFETY: this process has one thread.
            if matches!(unsafe { nix::unistd::fork() }, Ok(nix::unistd::ForkResult::Child)) {
                let _ = std::io::copy(&mut std::io::stdin(), &mut std::io::sink());
                bald_process_lifetime::unix::exit_now(0);
            }
            bald_process_lifetime::unix::exit_now(23);
        }
        // The parent must release its copy of a lock before waiting for
        // the child. Otherwise an execed tool cannot acquire it.
        Ok("lock") => {
            let path = std::env::temp_dir().join(format!("bald-fork-lock-{}", std::process::id()));
            let file = std::fs::File::create_new(&path).unwrap();
            let next = std::fs::File::options().write(true).open(&path).unwrap();
            std::fs::remove_file(path).unwrap();
            file.lock().unwrap();
            let mut held = Some(file);
            let _done = bald_subprocess::fork_early_exit_closing(out, &mut held).unwrap();
            drop(held.take().unwrap());
            let until = std::time::Instant::now() + std::time::Duration::from_secs(5);
            loop {
                match next.try_lock() {
                    Ok(()) => break,
                    Err(std::fs::TryLockError::WouldBlock) => {
                        assert!(std::time::Instant::now() < until, "parent kept the recording lock");
                        std::thread::yield_now();
                    }
                    Err(error) => panic!("taking the released lock: {error}"),
                }
            }
            std::process::exit(27);
        }
        // The verifier must also be able to propagate a real-time
        // termination signal outside the portable Signal enum.
        #[cfg(target_os = "linux")]
        Ok("realtime") => {
            bald_process_lifetime::unix::reraise(libc::SIGRTMAX());
            std::process::exit(5);
        }
        Ok("signal") => {
            let _done = bald_subprocess::fork_early_exit(out).unwrap();
            nix::sys::signal::raise(nix::sys::signal::Signal::SIGKILL).unwrap();
            std::process::exit(5);
        }
        // Beside another thread the link stays in this process.
        Ok("threaded") => {
            let (_stop, wait) = std::sync::mpsc::channel::<()>();
            std::thread::spawn(move || wait.recv());
            let forked = bald_subprocess::fork_early_exit(out).is_some();
            bald_process_lifetime::unix::exit_now(if forked { 3 } else { 4 });
        }
        _ => {}
    }
    #[cfg(target_os = "linux")]
    {
        use std::os::unix::process::ExitStatusExt as _;
        let status =
            std::process::Command::new(std::env::current_exe().unwrap()).env(CHILD, "realtime").status().unwrap();
        assert_eq!(status.signal(), Some(libc::SIGRTMAX()));
    }
    let (stdin, _open) = std::io::pipe().unwrap();
    let run = |mode: &str| {
        let mut command = std::process::Command::new(std::env::current_exe().unwrap());
        command.env(CHILD, mode).stdin(stdin.try_clone().unwrap());
        // A build tool that ignores SIGCHLD passes that disposition on
        // through exec, and the kernel then reaps the link process itself:
        // the waiting parent cannot read its exit status. A failed link
        // must not exit 0.
        // SAFETY: signal is async-signal-safe.
        unsafe {
            command.pre_exec(|| {
                libc::signal(libc::SIGCHLD, libc::SIG_IGN);
                Ok(())
            });
        }
        command.status().unwrap().code()
    };
    assert_eq!(run("alone"), Some(3), "a failed link fails when SIGCHLD is ignored");
    assert_eq!(run("threaded"), Some(4), "a process with other threads does not fork");
    assert_eq!(run("success"), Some(0), "the completion byte releases the parent before teardown");
    #[cfg(target_os = "linux")]
    assert_eq!(run("held"), Some(23), "a process that holds the pipe does not keep the parent waiting");
    // The released process is orphaned: adopt it to see how it ends.
    #[cfg(target_os = "linux")]
    {
        use nix::sys::wait::{WaitStatus, wait};
        // SAFETY: PR_SET_CHILD_SUBREAPER takes one integer.
        assert_eq!(unsafe { libc::prctl(libc::PR_SET_CHILD_SUBREAPER, 1 as libc::c_ulong) }, 0);
        assert_eq!(run("rewritten"), Some(0), "the link succeeded");
        assert!(matches!(wait(), Ok(WaitStatus::Exited(_, 1))), "a rewritten input ends the teardown without a signal");
    }
    assert_eq!(run("drop"), Some(19), "closing the writer does not signal success");
    assert_eq!(run("signal"), Some(128 + libc::SIGKILL), "a signaled child reports the shell status");
    assert_eq!(run("lock"), Some(27), "the parent releases its copy of the recording lock");
    println!("fork: {} checks passed", 6 + 3 * usize::from(cfg!(target_os = "linux")));
}

#[cfg(not(unix))]
fn main() {}
