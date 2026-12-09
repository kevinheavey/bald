//! Renames of a link's outputs that tolerate other processes briefly
//! holding the files.

use std::path::Path;

/// `std::fs::rename`, retried on Windows while another process briefly holds
/// either file: antivirus scanning a file just closed, the search indexer, a
/// sync client. As LLVM's `sys::fs::rename` (and so LLD), up to 200 tries
/// 10 ms apart, then the last error. Only for renames whose failure fails the
/// link: where a refusal has a fallback, retrying only delays it. Unlike
/// LLVM, a destination that is a directory or read-only fails at once: Windows
/// reports both as access denied, and waiting cannot change them.
pub fn rename(from: &Path, to: &Path) -> std::io::Result<()> {
    #[cfg(windows)]
    {
        use windows_sys::Win32::Foundation::{ERROR_ACCESS_DENIED, ERROR_LOCK_VIOLATION, ERROR_SHARING_VIOLATION};
        let held = |error: &std::io::Error| {
            error.raw_os_error().is_some_and(|code| {
                [ERROR_ACCESS_DENIED, ERROR_SHARING_VIOLATION, ERROR_LOCK_VIOLATION].contains(&(code as u32))
            })
        };
        let permanent = || {
            std::fs::symlink_metadata(to).is_ok_and(|metadata| metadata.is_dir() || metadata.permissions().readonly())
        };
        let mut tries = 1;
        loop {
            match std::fs::rename(from, to) {
                Err(error) if tries < 200 && held(&error) && (tries > 1 || !permanent()) => {
                    tries += 1;
                    std::thread::sleep(std::time::Duration::from_millis(10));
                }
                result => return result,
            }
        }
    }
    #[cfg(not(windows))]
    std::fs::rename(from, to)
}
