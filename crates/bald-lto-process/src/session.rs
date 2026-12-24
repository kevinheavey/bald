//! Tie a worker to its link: it ends when the link does.
use std::fs::File;
use std::io;
#[cfg(target_os = "linux")]
use std::sync::atomic::{AtomicU32, Ordering::Relaxed};

/// Start to serve the link at the other end of `socket`, before a plugin is
/// loaded. Returns a second descriptor of the socket.
pub fn begin(socket: &File) -> io::Result<File> {
    #[cfg(target_os = "linux")]
    end_with_link();
    socket.try_clone()
}

/// The link process this worker serves.
#[cfg(target_os = "linux")]
static LINK: AtomicU32 = AtomicU32::new(0);

/// End this process when its parent, the link, ends. The plugin's code
/// generation reads nothing from the link, so it would run on for nobody.
///
/// The kernel sends the signal when the thread that started this process
/// ends, which can be before the link does; the handler then finds the same
/// parent and returns, and the signal comes again for the thread that took
/// over.
#[cfg(target_os = "linux")]
pub fn end_with_link() {
    extern "C" fn link_thread_ended(_: libc::c_int) {
        if std::os::unix::process::parent_id() != LINK.load(Relaxed) {
            bald_process_lifetime::unix::exit_now(1);
        }
    }
    LINK.store(std::os::unix::process::parent_id(), Relaxed);
    // A signal LLVM and GCC leave alone; the last one is Valgrind's.
    let signal = libc::SIGRTMAX() - 1;
    // SAFETY: a zeroed sigaction is valid; the handler only calls getppid
    // and _exit and reads an atomic, and the signal set is this frame's.
    unsafe {
        let mut action: libc::sigaction = std::mem::zeroed();
        action.sa_sigaction = link_thread_ended as extern "C" fn(libc::c_int) as libc::sighandler_t;
        action.sa_flags = libc::SA_RESTART;
        let mut set: libc::sigset_t = std::mem::zeroed();
        if libc::sigaction(signal, &raw const action, std::ptr::null_mut()) != 0
            || libc::sigemptyset(&raw mut set) != 0
            || libc::sigaddset(&raw mut set, signal) != 0
            || libc::pthread_sigmask(libc::SIG_UNBLOCK, &raw const set, std::ptr::null_mut()) != 0
            || libc::prctl(libc::PR_SET_PDEATHSIG, signal as libc::c_ulong) != 0
        {
            return;
        }
    }
    // The link may have ended before the kernel was asked.
    link_thread_ended(signal);
}
