//! Process control for one-shot links and their children.

use nix::libc;
use nix::unistd::{ForkResult, fork};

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
