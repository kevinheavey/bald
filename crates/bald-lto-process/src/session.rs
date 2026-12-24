//! Tie a worker to its link: it ends when the link does, and no process its
//! plugin forks can keep the link's socket open.
use std::fs::File;
use std::io;
use std::os::fd::{AsFd as _, AsRawFd as _};
#[cfg(target_os = "linux")]
use std::sync::atomic::AtomicU32;
use std::sync::atomic::{AtomicI32, Ordering::Relaxed};

/// The socket an executed worker is given as its standard input.
pub fn from_stdin() -> io::Result<File> {
    let socket = std::io::stdin().as_fd().try_clone_to_owned()?;
    // A program the plugin starts must neither read the session nor, by
    // outliving this process, keep it open.
    if let Ok(null) = File::open("/dev/null") {
        rustix::stdio::dup2_stdin(null)?;
    }
    Ok(File::from(socket))
}

/// Start to serve the link at the other end of `socket`, before a plugin is
/// loaded. Returns a second descriptor of the socket.
pub fn begin(socket: &File) -> io::Result<File> {
    #[cfg(target_os = "linux")]
    end_with_link();
    let second = socket.try_clone()?;
    close_in_forks([socket, &second]);
    Ok(second)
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

static SOCKET: [AtomicI32; 2] = [const { AtomicI32::new(-1) }; 2];

/// Have processes the plugin forks close the worker's two descriptors of its
/// socket: the link learns that the worker ended from the end of the stream,
/// which such a process would hold back for as long as it lives.
fn close_in_forks(socket: [&File; 2]) {
    extern "C" fn close() {
        for fd in &SOCKET {
            // SAFETY: closes this forked process's own copy, which the
            // plugin that runs in it knows nothing of.
            unsafe { libc::close(fd.load(Relaxed)) };
        }
    }
    for (slot, file) in SOCKET.iter().zip(socket) {
        slot.store(file.as_raw_fd(), Relaxed);
    }
    // SAFETY: the handler only calls close, which is async-signal-safe.
    unsafe { libc::pthread_atfork(None, None, Some(close)) };
}
