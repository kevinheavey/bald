//! Process control for one-shot links and their children.

use bald_par::Mutex;
use nix::libc;
use nix::unistd::{ForkResult, fork};
use std::io::Write as _;
use std::path::PathBuf;
use std::sync::atomic::{AtomicBool, Ordering};

/// End the process without running exit handlers or flushing copied buffers.
/// Safe to call in a child between fork and exec, and after discarding the
/// one-shot link's heap.
#[inline]
pub fn exit_now(status: libc::c_int) -> ! {
    // SAFETY: _exit accepts any exit status and is async-signal-safe.
    unsafe { libc::_exit(status) }
}

#[inline]
fn restore_default(signal: libc::c_int) -> bool {
    // SAFETY: install only the default disposition. This is async-signal-safe
    // and never interprets the previous handler pointer.
    unsafe { libc::signal(signal, libc::SIG_DFL) != libc::SIG_ERR }
}

/// Restore the default disposition and deliver the signal to this thread.
/// Keep the kernel number so the verifier can propagate real-time signals
/// as well. A blocked signal may only take effect on leaving its handler.
#[inline]
pub fn reraise(signal: libc::c_int) {
    restore_default(signal);
    // SAFETY: raise is async-signal-safe and reports invalid signal numbers.
    unsafe { libc::raise(signal) };
}

/// Whether the caller was told of the finished link; see [`outlive_link`].
static OUTLIVED: AtomicBool = AtomicBool::new(false);

/// The caller has its output, and what this process still does is for a later
/// link. The build may now rewrite an input this process has mapped, and
/// reading past the new end raises SIGBUS: from here on, [`end_by`] it is a
/// quiet exit instead of a core dump.
pub fn outlive_link() {
    OUTLIVED.store(true, Ordering::Relaxed);
}

/// Whether [`outlive_link`] was called.
pub(crate) fn outlived() -> bool {
    OUTLIVED.load(Ordering::Relaxed)
}

/// Die of the signal being handled, once its cleanup is done.
pub fn end_by(signal: libc::c_int) {
    if signal == libc::SIGBUS && outlived() {
        exit_now(1);
    }
    reraise(signal);
    // The first process of a container (a pid namespace) does not die of its
    // own signals. Any other takes this one on leaving the handler.
    if nix::unistd::getpid().as_raw() == 1 {
        exit_now(128 + signal);
    }
}

/// Wait in a signal handler for other threads to be `done`, which normally
/// takes microseconds. One of them can also hang in a call on a stalled file
/// system, or need a lock that the interrupted thread holds: give up after
/// about a second. Async-signal-safe.
pub fn wait_briefly(done: impl Fn() -> bool) {
    const SPINS: u32 = 1000;
    const SLEEPS: u32 = 1000;
    let pause = libc::timespec { tv_sec: 0, tv_nsec: 1_000_000 };
    for round in 0..SPINS + SLEEPS {
        if done() {
            return;
        }
        if round < SPINS {
            std::hint::spin_loop();
        } else {
            // SAFETY: reads an initialized time and does not write one back.
            unsafe { libc::nanosleep(&pause, std::ptr::null_mut()) };
        }
    }
}

/// Directories [`abandon`] removes.
static STAGED: Mutex<Vec<PathBuf>> = Mutex::new(Vec::new());

/// Have [`abandon`] remove `directory`, whose removal is otherwise left to an
/// exit handler.
pub fn stage_directory(directory: PathBuf) {
    STAGED.with(|staged| staged.push(directory));
}

/// End a failed process while a plugin's threads may still be running. `exit`
/// would destroy the plugin's globals under them (LLVM's backend threads then
/// crash), so only what Bald itself has left to do is done: remove the staged
/// directories and flush the output. The lock is held to the end, so another
/// failing thread waits here and cannot end the process half way through.
pub fn abandon(status: libc::c_int) -> ! {
    STAGED.with(|staged| -> ! {
        for directory in std::mem::take(staged) {
            let _ = std::fs::remove_dir_all(directory);
        }
        let _ = std::io::stdout().flush();
        // SAFETY: flushing every C stream has no preconditions.
        unsafe { libc::fflush(std::ptr::null_mut()) };
        exit_now(status)
    })
}

/// Fork a worker whose status the parent can collect. A build tool may
/// have left SIGCHLD ignored, causing the kernel to reap the child itself.
///
/// # Safety
/// The caller must own the one-shot process before other threads or
/// plugins start, including any inherited fork and exit handlers. Both
/// branches continue running Rust code.
#[inline]
pub unsafe fn fork_reapable() -> Option<ForkResult> {
    if !restore_default(libc::SIGCHLD) {
        return None;
    }
    // SAFETY: the caller guarantees the pre-thread fork boundary above.
    unsafe { fork() }.ok()
}

/// Let a write past `RLIMIT_FSIZE` fail with `EFBIG`, which the link reports
/// and cleans up after, instead of killing the process with SIGXFSZ. A
/// handler and not `SIG_IGN`: a program the link starts gets the default back.
pub fn report_file_size_limit() {
    extern "C" fn nothing(_: libc::c_int) {}
    use nix::sys::signal::{SaFlags, SigAction, SigHandler, SigSet, Signal, sigaction};
    let action = SigAction::new(SigHandler::Handler(nothing), SaFlags::SA_RESTART, SigSet::empty());
    // SAFETY: the handler does nothing, so it is async-signal-safe.
    let _ = unsafe { sigaction(Signal::SIGXFSZ, &action) };
}

#[cfg(test)]
mod tests {
    /// The kernel discards the signals a pid namespace's first process sends itself.
    #[cfg(target_os = "linux")]
    #[test]
    fn a_signal_ends_the_first_process_of_a_pid_namespace() {
        use std::os::unix::process::ExitStatusExt as _;
        const CHILD: &str = "BALD_TEST_ENDED_BY_SIGNAL";
        if std::env::var_os(CHILD).is_some() {
            super::end_by(nix::libc::SIGTERM);
            unreachable!("the signal did not end the process");
        }
        let run = |mut command: std::process::Command| {
            let test = "unix::tests::a_signal_ends_the_first_process_of_a_pid_namespace";
            command.env(CHILD, "1").args(["--exact", test]).output().unwrap().status
        };
        let program = std::env::current_exe().unwrap();
        assert_eq!(run(std::process::Command::new(&program)).signal(), Some(nix::libc::SIGTERM));
        let unshare = || {
            let mut unshare = std::process::Command::new("unshare");
            unshare.args(["--user", "--pid", "--fork"]);
            unshare
        };
        if unshare().arg("true").output().is_ok_and(|output| output.status.success()) {
            let mut command = unshare();
            command.arg(&program);
            assert_eq!(run(command).code(), Some(128 + nix::libc::SIGTERM));
        }
    }

    /// Several of a plugin's threads can fail at once. The first to end the
    /// process must finish removing the directories.
    #[test]
    fn abandoning_from_two_threads_still_removes_the_staged_directory() {
        const CHILD: &str = "BALD_TEST_ABANDONED_TWICE";
        if let Some(directory) = std::env::var_os(CHILD) {
            super::stage_directory(directory.into());
            std::thread::scope(|scope| {
                for _ in 0..2 {
                    scope.spawn(|| super::abandon(3));
                }
            });
        }
        let directory = tempfile::tempdir().unwrap();
        let staged = directory.path().join("staged");
        std::fs::create_dir(&staged).unwrap();
        for part in 0..2000 {
            std::fs::write(staged.join(part.to_string()), b"").unwrap();
        }
        let status = std::process::Command::new(std::env::current_exe().unwrap())
            .env(CHILD, &staged)
            .args(["--exact", "unix::tests::abandoning_from_two_threads_still_removes_the_staged_directory"])
            .output()
            .unwrap()
            .status;
        assert_eq!(status.code(), Some(3));
        assert!(!staged.exists());
    }
}
