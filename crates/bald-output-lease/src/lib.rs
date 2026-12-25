//! Protect a published executable while a background task copies its bytes.
//! A hard link is harmless. A conflicting writer must be released promptly,
//! even if the copy is blocked in the filesystem.
#![cfg(target_os = "linux")]

use linux_raw_sys::general::{
    BTRFS_SUPER_MAGIC, EXT4_SUPER_MAGIC, F_OWNER_TID, F_SETOWN_EX, F_SETSIG, TMPFS_MAGIC, XFS_SUPER_MAGIC, f_owner_ex,
};
use nix::errno::Errno;
use nix::poll::{PollFd, PollFlags, PollTimeout, poll};
use nix::sys::signal::{SigSet, SigmaskHow, Signal, sigprocmask};
use nix::sys::signalfd::{SfdFlags, SignalFd};
use std::fs::File;
use std::io;
use std::os::fd::{AsFd as _, AsRawFd as _};
use std::os::unix::net::UnixStream;
use std::sync::mpsc;
use std::thread::{self, JoinHandle};

/// Take a write lease on `file` and release it at once: the kernel grants
/// one only while nothing else has the file open or mapped.
///
/// Whoever opens the file in between waits, and the kernel signals this
/// process: with SIGIO unless told otherwise, which would end it without a
/// word (an editor's or an indexer's open is enough, as is one of the
/// linker's own read-ahead threads). It sends SIGURG instead, ignored by
/// default.
pub fn check_exclusive(file: &File) -> io::Result<()> {
    let fd = file.as_raw_fd();
    // SAFETY: file owns fd, and each of these takes an integer.
    let refused = unsafe {
        libc::fcntl(fd, F_SETSIG as i32, libc::SIGURG) != 0
            || libc::fcntl(fd, libc::F_SETLEASE, libc::F_WRLCK) != 0
            || libc::fcntl(fd, libc::F_SETLEASE, libc::F_UNLCK) != 0
    };
    if refused { Err(io::Error::last_os_error()) } else { Ok(()) }
}

/// Whether this process has `file` mapped, or that cannot be told. Unlike a
/// lease, this works for a file of another user's.
pub fn mapped_here(file: &File) -> bool {
    if file.metadata().is_ok_and(|metadata| metadata.len() == 0) {
        return false;
    }
    let Some((maps, probe)) = Probe::new(file) else { return true };
    rows(&maps).any(|row| row.0 != probe.start && row.1 == probe.device && row.2 == probe.inode)
}

/// Whether another process has `file` mapped, as Wine has a program it runs,
/// or that cannot be told. Unlike a lease, this passes over one that only has
/// the file open. It reads the mappings of every process, so ask it only once
/// [`check_exclusive`] was refused. A process whose mappings this one may not
/// read does not count: there is nearly always one (another user's), and it
/// would make every answer "mapped".
pub fn mapped_elsewhere(file: &File) -> bool {
    if file.metadata().is_ok_and(|metadata| metadata.len() == 0) {
        return false;
    }
    let Some((_, probe)) = Probe::new(file) else { return true };
    let Ok(processes) = std::fs::read_dir("/proc") else { return true };
    let own = std::process::id();
    processes.flatten().any(|process| {
        let id = process.file_name().to_str().and_then(|name| name.parse::<u32>().ok());
        id.is_some_and(|id| id != own)
            && std::fs::read(process.path().join("maps"))
                .is_ok_and(|maps| rows(&maps).any(|row| row.1 == probe.device && row.2 == probe.inode))
    })
}

/// A mapping of a file, and how `/proc/PID/maps` names the file. The device
/// there need not be the one `stat` reports (Btrfs and OverlayFS), so this
/// takes both from the row of a mapping of its own.
struct Probe {
    start: usize,
    device: Vec<u8>,
    inode: Vec<u8>,
}

impl Probe {
    /// With this process's mappings, of which the probe's is one.
    fn new(file: &File) -> Option<(Vec<u8>, Self)> {
        let map = memmap2::MmapOptions::new().len(1).map_raw_read_only(file).ok()?;
        let maps = std::fs::read("/proc/self/maps").ok()?;
        let (start, device, inode) = rows(&maps).find(|row| row.0 == map.as_ptr().addr())?;
        let probe = Self { start, device: device.to_vec(), inode: inode.to_vec() };
        Some((maps, probe))
    }
}

/// The start, device and inode of each `start-end permissions offset device inode path`.
fn rows(maps: &[u8]) -> impl Iterator<Item = (usize, &[u8], &[u8])> {
    maps.split(|&byte| byte == b'\n').filter_map(|row| {
        let mut fields = row.split(|&byte| byte == b' ');
        let start = fields.next()?.split(|&byte| byte == b'-').next()?;
        let start = usize::from_str_radix(std::str::from_utf8(start).ok()?, 16).ok()?;
        Some((start, fields.nth(2)?, fields.next()?))
    })
}

pub struct ReadLease {
    stop: UnixStream,
    watcher: JoinHandle<bool>,
}

/// Only local filesystems where opens through other names share VFS lease
/// state. In particular an overlay lease cannot exclude an underlying writer.
fn local_file(file: &File) -> bool {
    use bald_output_policy::ZFS_SUPER_MAGIC;
    const LOCAL: [u32; 5] = [TMPFS_MAGIC, EXT4_SUPER_MAGIC, XFS_SUPER_MAGIC, BTRFS_SUPER_MAGIC, ZFS_SUPER_MAGIC];
    nix::sys::statfs::fstatfs(file).is_ok_and(|fs| LOCAL.contains(&(fs.filesystem_type().0 as u32)))
}

impl ReadLease {
    pub fn acquire(source: &File) -> io::Result<Self> {
        if !local_file(source) {
            return Err(io::ErrorKind::Unsupported.into());
        }
        // The watcher alone owns this open file description. Closing it
        // releases the lease even if a writer interrupted an ongoing copy.
        let guard = File::open(format!("/proc/self/fd/{}", source.as_raw_fd()))?;
        let (stop, wake) = UnixStream::pair()?;
        let (ready, started) = mpsc::sync_channel(1);
        let watcher = thread::Builder::new().name("bald-output-lease".into()).spawn(move || {
            let signals = match subscribe(&guard) {
                Ok(signals) => signals,
                Err(error) => {
                    let _ = ready.send(Err(error));
                    return false;
                }
            };
            if ready.send(Ok(())).is_err() {
                return false;
            }
            let mut events = [wake.as_fd(), signals.as_fd()].map(|fd| PollFd::new(fd, PollFlags::POLLIN));
            loop {
                match poll(&mut events, PollTimeout::NONE) {
                    Err(Errno::EINTR) => continue,
                    Err(_) => return false,
                    Ok(_) => break,
                }
            }
            // F_GETLEASE also catches a pending or timed-out break
            // when completion and the writer wake us together.
            events[0].revents().is_some_and(|flags| flags.intersects(PollFlags::POLLIN | PollFlags::POLLHUP))
                && events[1].any() == Some(false)
                // SAFETY: guard owns the leased file description.
                && unsafe { libc::fcntl(guard.as_raw_fd(), libc::F_GETLEASE) } == libc::F_RDLCK
        })?;
        started.recv().map_err(io::Error::other)??;
        Ok(Self { stop, watcher })
    }

    /// Call only after the independent destination is complete. Dropping
    /// an unfinished lease also wakes the watcher and releases the writer.
    pub fn finish(self) -> bool {
        let _ = self.stop.shutdown(std::net::Shutdown::Both);
        drop(self.stop);
        self.watcher.join().unwrap_or(false)
    }
}

fn subscribe(file: &File) -> io::Result<SignalFd> {
    // On Linux sigprocmask changes only this watcher thread. Its directed
    // SIGIO must stay blocked until the thread exits.
    let mask = SigSet::from(Signal::SIGIO);
    sigprocmask(SigmaskHow::SIG_BLOCK, Some(&mask), None)?;
    let signals = SignalFd::with_flags(&mask, SfdFlags::SFD_CLOEXEC)?;
    let owner = f_owner_ex { type_: F_OWNER_TID as i32, pid: nix::unistd::gettid().as_raw() };
    let fd = file.as_raw_fd();
    // SAFETY: file owns fd and owner lives through F_SETOWN_EX. F_SETLEASE takes an integer.
    unsafe {
        if libc::fcntl(fd, F_SETOWN_EX as i32, &owner) < 0 || libc::fcntl(fd, libc::F_SETLEASE, libc::F_RDLCK) < 0 {
            return Err(io::Error::last_os_error());
        }
    }
    Ok(signals)
}
