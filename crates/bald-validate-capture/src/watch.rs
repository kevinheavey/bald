//! Linux local filesystems. Watch each component *before* resolving it, even
//! for a dangling symlink or a missing search candidate. A directory watch
//! alone cannot see writes via a different hard link, so watch file inodes too.
use super::invalid;
use rustix::fs::inotify::{self, CreateFlags, Reader, WatchFlags};
use std::collections::{BTreeMap, BTreeSet};
use std::ffi::{OsStr, OsString};
use std::io;
use std::mem::MaybeUninit;
use std::os::fd::OwnedFd;
use std::os::unix::ffi::OsStrExt;
use std::path::{Component, Path, PathBuf};

// inotify observes local changes only. Check directories as well as
// files, since a remotely created higher-priority candidate is a change.
// Overlay mounts still require a local backing store and stable mounts.
fn local(path: &Path) -> io::Result<()> {
    let kind = rustix::fs::statfs(path)?.f_type as u32;
    match kind {
        0xef53 | 0x58465342 | 0x9123683e | 0x2fc12fc1 // ext*, XFS, Btrfs, ZFS
        | 0x01021994 | 0x858458f6 | 0x794c7630 // tmpfs, ramfs, overlayfs
        | 0xf2f52010 | 0xe0f5e1e2 | 0x73717368 => Ok(()), // F2FS, EROFS, SquashFS
        _ => Err(invalid(format!("unverified capture filesystem {kind:#x} at {}", path.display()))),
    }
}

pub(super) struct Watches {
    fd: OwnedFd,
    dirs: BTreeMap<PathBuf, i32>,
    names: BTreeMap<i32, BTreeSet<OsString>>,
    paths: BTreeMap<i32, PathBuf>,
}

impl Watches {
    pub fn new() -> io::Result<Self> {
        let fd = inotify::init(CreateFlags::NONBLOCK | CreateFlags::CLOEXEC)?;
        Ok(Self { fd, dirs: BTreeMap::new(), names: BTreeMap::new(), paths: BTreeMap::new() })
    }

    pub fn track(&mut self, path: &Path) -> io::Result<()> {
        if !path.is_absolute() {
            return Err(invalid("expected absolute capture path"));
        }
        // A failed watch must never look like a search miss to the caller.
        self.walk(path, &mut 40).map(|_| ()).map_err(|e| invalid(format!("cannot monitor {}: {e}", path.display())))
    }

    fn walk(&mut self, path: &Path, links: &mut u8) -> io::Result<Option<PathBuf>> {
        let mut current = PathBuf::from("/");
        for component in path.components() {
            let name = match component {
                Component::Normal(name) => name,
                Component::ParentDir => {
                    current.pop();
                    continue;
                }
                Component::RootDir | Component::CurDir | Component::Prefix(_) => continue,
            };
            let wd = if let Some(&wd) = self.dirs.get(&current) {
                wd
            } else {
                local(&current)?;
                let mask = WatchFlags::ONLYDIR
                    | WatchFlags::DONT_FOLLOW
                    | WatchFlags::CREATE
                    | WatchFlags::DELETE
                    | WatchFlags::MOVE
                    | WatchFlags::MOVE_SELF
                    | WatchFlags::DELETE_SELF;
                let wd = inotify::add_watch(&self.fd, &current, mask)?;
                self.paths.insert(wd, current.clone());
                self.dirs.insert(current.clone(), wd);
                wd
            };
            self.names.entry(wd).or_default().insert(name.to_owned());
            current.push(name);
            if self.dirs.contains_key(&current) {
                continue;
            }
            match current.symlink_metadata() {
                Err(e) if e.kind() == io::ErrorKind::NotFound => return Ok(None),
                Err(e) => return Err(e),
                Ok(m) if m.is_symlink() => {
                    *links = links.checked_sub(1).ok_or_else(|| invalid("too many symlinks"))?;
                    let target = current.read_link()?;
                    current.pop();
                    let Some(resolved) = self.walk(&current.join(target), links)? else {
                        return Ok(None);
                    };
                    current = resolved;
                }
                Ok(m) if m.is_file() => {
                    local(&current)?;
                    // Shared mmap writes need not produce MODIFY. Retire the
                    // capture on close of any writable handle, even through
                    // another name and even if its final contents match.
                    let mask = WatchFlags::MODIFY | WatchFlags::CLOSE_WRITE | WatchFlags::DONT_FOLLOW;
                    let wd = inotify::add_watch(&self.fd, &current, mask)?;
                    self.paths.insert(wd, current.clone());
                }
                Ok(_) => {}
            }
        }
        Ok(Some(current))
    }

    pub fn check(self) -> io::Result<()> {
        let mut buf = [MaybeUninit::uninit(); 8192];
        let mut events = Reader::new(&self.fd, &mut buf);
        loop {
            let event = match events.next() {
                Err(rustix::io::Errno::AGAIN) => return Ok(()),
                Err(rustix::io::Errno::INTR) => continue,
                other => other?,
            };
            // Includes queue overflow (wd == -1), unmount and lost watches.
            let mut path = self.paths.get(&event.wd()).ok_or_else(|| invalid("lost input events"))?.clone();
            if let Some(name) = event.file_name() {
                let name = OsStr::from_bytes(name.to_bytes());
                if self.names.get(&event.wd()).is_some_and(|names| !names.contains(name)) {
                    continue;
                }
                path.push(name);
            }
            return Err(invalid(format!("changed during capture: {}", path.display())));
        }
    }
}
