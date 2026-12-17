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
                // SAFETY: the forked link process fails without notifying.
                unsafe { libc::_exit(3) };
            }
            std::process::exit(5);
        }
        // A failure during teardown comes after the parent has been released.
        Ok("success") => {
            let fd = bald_subprocess::fork_early_exit(out).unwrap();
            bald_subprocess::notify_parent(fd).unwrap();
            std::process::exit(3);
        }
        // Beside another thread the link stays in this process.
        Ok("threaded") => {
            let (_stop, wait) = std::sync::mpsc::channel::<()>();
            std::thread::spawn(move || wait.recv());
            let forked = bald_subprocess::fork_early_exit(out).is_some();
            // SAFETY: a forked child would leave at once, as the test expects of none.
            unsafe { libc::_exit(if forked { 3 } else { 4 }) };
        }
        _ => {}
    }
    let run = |mode: &str| {
        let mut command = std::process::Command::new(std::env::current_exe().unwrap());
        command.env(CHILD, mode);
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
    println!("fork: 3 checks passed");
}

#[cfg(not(unix))]
fn main() {}
