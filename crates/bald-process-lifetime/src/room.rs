//! Whether a fault on a mapped output means that its file system is full.
//! Everything here is async-signal-safe.

use nix::libc;
use std::ffi::CStr;

/// Why the file at `path` cannot grow, if it cannot for want of room: a
/// store to a page of its mapping that has no block then raises SIGBUS.
/// Call it for a file about to be removed, as it writes to its end.
#[cold]
pub fn exhausted(path: &CStr) -> Option<libc::c_int> {
    let zeros = [0u8; 4096];
    // SAFETY: `path` is NUL-terminated, the buffer outlives the calls, and
    // the descriptor is this function's own.
    unsafe {
        let file = libc::open(path.as_ptr(), libc::O_WRONLY | libc::O_APPEND | libc::O_CLOEXEC | libc::O_NOFOLLOW);
        if file < 0 {
            return None;
        }
        // The faulting page needed one block; a few tell of one freed since.
        let full = (0..16).find_map(|_| {
            if libc::write(file, zeros.as_ptr().cast(), zeros.len()) >= 0 {
                return None;
            }
            nix::errno::Errno::last_raw().into()
        });
        libc::close(file);
        full.filter(|&error| matches!(error, libc::ENOSPC | libc::EDQUOT))
    }
}

/// Report the lack of room [`exhausted`] found, if any, as the check made
/// ahead of most links does, and end the process.
#[cold]
pub fn fail(exhausted: Option<libc::c_int>) {
    let Some(error) = exhausted else { return };
    let message: &[u8] = if error == libc::EDQUOT {
        b"bald: error[environment]: no room on the file system for the output file: Disk quota exceeded\n"
    } else {
        b"bald: error[environment]: no room on the file system for the output file: No space left on device\n"
    };
    // SAFETY: writes an initialized buffer to standard error.
    unsafe { libc::write(libc::STDERR_FILENO, message.as_ptr().cast(), message.len()) };
    crate::unix::exit_now(1)
}
