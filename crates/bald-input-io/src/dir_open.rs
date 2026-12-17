//! Open inputs relative to their directory. A link names most of its inputs
//! by paths that share a directory (a build's object directory, rustc's
//! temporary one), and resolving each path from the root again costs a
//! component lookup and permission check per directory level: on a
//! 2,000-object link (`/home/user/reference/bench/w1/s123.o`), 1.0 us of
//! the 7 us an input's open, reads and close took.
//!
//! Each thread remembers the directory of the input it opened last. The
//! second input in a row from the same directory opens that directory
//! (`O_PATH`) and resolves this and later names from it with `openat`;
//! inputs from changing directories keep plain opens and pay only a
//! comparison. Resolving a name from its directory's descriptor is what
//! resolving the whole path does once the walk reaches that directory.
//! A directory is remembered for one link only ([`new_link`]): a build may
//! replace a directory between links (Cargo recreates a build script's
//! `out/`), and the descriptor would still name the old one.

use nix::fcntl::{AtFlags, OFlag, openat};
use nix::sys::stat::{Mode, fstatat};
use std::cell::RefCell;
use std::fs::File;
use std::io;
use std::os::fd::OwnedFd;
use std::os::unix::ffi::OsStrExt;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

struct Last {
    link: u64,
    directory: PathBuf,
    descriptor: Option<OwnedFd>,
}

static LINK: AtomicU64 = AtomicU64::new(0);

/// Forget every thread's remembered directory: a new link begins.
pub fn new_link() {
    LINK.fetch_add(1, Ordering::Relaxed);
}

thread_local! {
    static LAST: RefCell<Option<Last>> = const { RefCell::new(None) };
}

/// Open `path` read-only with `O_CLOEXEC` and `flags`, as `open(2)` would.
pub fn open(path: &Path, flags: libc::c_int) -> io::Result<File> {
    with_remembered(path, |dir, name| {
        let flags = OFlag::O_RDONLY | OFlag::O_CLOEXEC | OFlag::from_bits_retain(flags);
        openat(dir, name, flags, Mode::empty()).map(File::from).map_err(io::Error::from)
    })
    .unwrap_or_else(|| plain(path, flags))
}

/// The length of the regular file `path` names, following links, as
/// `stat(2)` finds it: `None` for other kinds of file.
pub fn regular_file_len(path: &Path) -> io::Result<Option<u64>> {
    with_remembered(path, |dir, name| {
        let stat = fstatat(dir, name, AtFlags::empty())?;
        Ok((stat.st_mode & libc::S_IFMT == libc::S_IFREG).then_some(stat.st_size as u64))
    })
    .unwrap_or_else(|| std::fs::metadata(path).map(|metadata| metadata.is_file().then_some(metadata.len())))
}

/// Borrow the cached directory for the duration of one relative lookup.
/// A failed lookup is still a result and must not retry the full path.
fn with_remembered<T>(path: &Path, lookup: impl FnOnce(&OwnedFd, &[u8]) -> T) -> Option<T> {
    let bytes = path.as_os_str().as_bytes();
    let name = match bytes.iter().rposition(|&byte| byte == b'/') {
        // A trailing slash, or a final `.`/`..`, means more than a name in
        // the directory; one without a directory part walks one component.
        Some(slash) if slash + 1 < bytes.len() && slash > 0 => &bytes[slash + 1..],
        _ => return None,
    };
    if name == b"." || name == b".." {
        return None;
    }
    let directory = Path::new(std::ffi::OsStr::from_bytes(&bytes[..bytes.len() - name.len() - 1]));
    let link = LINK.load(Ordering::Relaxed);
    LAST.with(|last| {
        let mut last = last.borrow_mut();
        match last.as_mut() {
            Some(last) if last.link == link && last.directory == directory => {
                if last.descriptor.is_none() {
                    last.descriptor = open_directory(directory);
                }
                Some(lookup(last.descriptor.as_ref()?, name))
            }
            _ => {
                *last = Some(Last { link, directory: directory.to_owned(), descriptor: None });
                None
            }
        }
    })
}

fn open_directory(directory: &Path) -> Option<OwnedFd> {
    nix::fcntl::open(directory, OFlag::O_PATH | OFlag::O_DIRECTORY | OFlag::O_CLOEXEC, Mode::empty()).ok()
}

fn plain(path: &Path, flags: libc::c_int) -> io::Result<File> {
    use std::os::unix::fs::OpenOptionsExt as _;
    std::fs::OpenOptions::new().read(true).custom_flags(flags).open(path)
}

#[cfg(test)]
mod tests {
    use super::{new_link, open};
    use std::io::Read;

    #[test]
    fn opens_what_the_path_names() {
        let root = std::env::temp_dir().join(format!("bald-dir-open-{}", std::process::id()));
        let sub = root.join("sub");
        std::fs::create_dir_all(&sub).unwrap();
        for index in 0..4 {
            std::fs::write(sub.join(format!("f{index}")), format!("{index}")).unwrap();
        }
        std::fs::write(root.join("f0"), "top").unwrap();
        let read = |path: &std::path::Path| {
            let mut text = String::new();
            open(path, 0).unwrap().read_to_string(&mut text).unwrap();
            text
        };
        for index in [0, 1, 2, 3, 1] {
            assert_eq!(read(&sub.join(format!("f{index}"))), index.to_string());
        }
        assert_eq!(read(&root.join("sub/../f0")), "top");
        for _ in 0..2 {
            assert_eq!(super::regular_file_len(&sub.join("f3")).unwrap(), Some(1));
            assert_eq!(super::regular_file_len(&root.join("sub")).unwrap(), None, "a directory");
            assert!(super::regular_file_len(&sub.join("missing")).is_err());
        }
        assert_eq!(read(&sub.join("./f2")), "2");
        // A trailing slash asks for a directory.
        let mut slash = sub.join("f1").into_os_string();
        slash.push("/");
        assert!(open(std::path::Path::new(&slash), 0).is_err());
        assert_eq!(open(&sub.join("missing"), 0).unwrap_err().kind(), std::io::ErrorKind::NotFound);
        // Both the plain and remembered paths must honor extra open flags.
        let alias = sub.join("alias");
        std::os::unix::fs::symlink("f1", &alias).unwrap();
        new_link();
        for _ in 0..2 {
            assert_eq!(open(&alias, libc::O_NOFOLLOW).unwrap_err().raw_os_error(), Some(libc::ELOOP));
        }
        assert_eq!(super::regular_file_len(&alias).unwrap(), Some(1));
        let file = open(&alias, libc::O_NONBLOCK).unwrap();
        use nix::fcntl::{FcntlArg, FdFlag, OFlag, fcntl};
        assert_ne!(fcntl(&file, FcntlArg::F_GETFD).unwrap() & FdFlag::FD_CLOEXEC.bits(), 0);
        assert_ne!(fcntl(&file, FcntlArg::F_GETFL).unwrap() & OFlag::O_NONBLOCK.bits(), 0);
        let invalid = sub.join("f1\0suffix");
        assert_eq!(open(&invalid, 0).unwrap_err().kind(), std::io::ErrorKind::InvalidInput);
        assert_eq!(super::regular_file_len(&invalid).unwrap_err().kind(), std::io::ErrorKind::InvalidInput);
        // The remembered directory replaced under the same name is the new one.
        std::fs::rename(&sub, root.join("old")).unwrap();
        std::fs::create_dir(&sub).unwrap();
        std::fs::write(sub.join("f1"), "new").unwrap();
        std::fs::write(sub.join("new-only"), "new").unwrap();
        let missing = sub.join("new-only");
        assert_eq!(open(&missing, 0).unwrap_err().kind(), std::io::ErrorKind::NotFound);
        assert_eq!(super::regular_file_len(&missing).unwrap_err().kind(), std::io::ErrorKind::NotFound);
        assert_eq!(read(&sub.join("f1")), "1", "within a link, the remembered directory");
        new_link();
        assert_eq!(read(&sub.join("f1")), "new", "a new link resolves the path again");
        std::fs::remove_dir_all(&root).unwrap();
    }
}
