//! Renames of a link's outputs that tolerate other processes briefly
//! holding the files.

use std::path::{Path, PathBuf};

/// When the directory forbids renames, only overwrite a writable regular
/// file at the original inode. Never truncate a symlink target, a peer or
/// an input of this link.
#[cfg(unix)]
pub fn writable_file(path: &Path, original: &std::fs::Metadata) -> Option<std::fs::File> {
    use std::os::unix::fs::MetadataExt;
    if !original.is_file() || original.nlink() != 1 {
        return None;
    }
    let file = std::fs::OpenOptions::new().read(true).write(true).open(path).ok()?;
    let current = file.metadata().ok()?;
    (current.dev() == original.dev() && current.ino() == original.ino() && current.nlink() == 1)
        .then_some(file)
        .filter(|file| !is_mapped_input(file))
}

/// Whether the existing output `file` is also an input this link has mapped,
/// which overwriting would destroy before it is copied. LLD's names allow
/// an output to be an input. Only Linux can tell.
pub fn is_mapped_input(file: &std::fs::File) -> bool {
    #[cfg(target_os = "linux")]
    return bald_output_lease::mapped_here(file);
    #[cfg(not(target_os = "linux"))]
    {
        let _ = file;
        false
    }
}

/// OverlayFS cannot prove an image is unused. Only permit the GNU
/// fallback for empty files and text outputs (such as link maps) there.
#[cfg(target_os = "linux")]
pub fn text_output(file: &std::fs::File) -> bool {
    use std::os::unix::fs::FileExt;
    let mut header = [0; 64];
    file.read_at(&mut header, 0)
        .is_ok_and(|n| header[..n].iter().all(|b| b.is_ascii_graphic() || b.is_ascii_whitespace()))
}

// Reserve room for the PID, counter and rollback suffix under NAME_MAX.
pub fn working_prefix(base: &std::ffi::OsStr) -> std::ffi::OsString {
    if base.len() > 220 {
        use std::hash::{DefaultHasher, Hash, Hasher};
        let mut hash = DefaultHasher::new();
        base.hash(&mut hash);
        return format!(".bald-{:016x}", hash.finish()).into();
    }
    let mut name = std::ffi::OsString::from(".");
    name.push(base);
    name
}

pub fn displaced_path(path: &Path) -> PathBuf {
    let id = std::process::id();
    let names = std::iter::once(format!("bald-old-{id}")).chain((1u32..).map(|n| format!("bald-old-{id}-{n}")));
    let mut candidates = names.map(|name| path.with_added_extension(name));
    candidates.find(|candidate| !candidate.exists()).expect("a free name below u32::MAX")
}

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
