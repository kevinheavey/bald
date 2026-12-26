//! Readahead for a link whose inputs are not in the page cache.
//!
//! Expansion opens and reads every input on a fixed pool of CPU workers, and
//! an uncached object costs its worker a synchronous disk read. With tens of
//! thousands of small inputs the pool keeps too few reads in flight to use
//! the drive. So the kernel is asked to read each file ahead, from threads
//! that only issue the advice, in command-line order with thin-archive
//! members after their archive.
//!
//! A warm link pays for one probing thread. It reads each file's first byte
//! with `RWF_NOWAIT`, which fails rather than waits when the page is not
//! cached. Only a miss widens the readahead, and enough hits without one
//! stop it.

use std::path::PathBuf;

/// Smaller links keep enough reads in flight themselves: cold Firefox and
/// Clang links did not change measurably with readahead.
pub const MIN_INPUTS: usize = 1024;

/// Readahead in progress. Dropping it stops the threads after their current
/// file: once expansion has read the inputs, advice only costs syscalls.
pub struct Prefetch {
    #[cfg(target_os = "linux")]
    shared: Option<std::sync::Arc<linux::Shared>>,
}

impl Drop for Prefetch {
    fn drop(&mut self) {
        #[cfg(target_os = "linux")]
        if let Some(shared) = &self.shared {
            shared.stop();
        }
    }
}

/// Start reading `paths` ahead if there are at least [`MIN_INPUTS`] of them.
pub fn start(paths: Vec<PathBuf>) -> Prefetch {
    #[cfg(target_os = "linux")]
    {
        Prefetch { shared: (!bald_execution::embedded() && paths.len() >= MIN_INPUTS).then(|| linux::start(paths)) }
    }
    #[cfg(not(target_os = "linux"))]
    {
        let _ = paths;
        Prefetch {}
    }
}

#[cfg(target_os = "linux")]
mod linux {
    use rustix::io::{Errno, ReadWriteFlags, preadv2};
    use std::io::IoSliceMut;
    use std::os::unix::ffi::OsStrExt;
    use std::path::{Path, PathBuf};
    use std::sync::Arc;
    use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering::Relaxed};

    /// Threads issuing advice once a miss shows the inputs are cold.
    const WIDTH: usize = 32;
    /// Cached first pages, with no miss, after which the link is warm.
    const WARM_PROBES: usize = 64;

    pub(crate) struct Shared {
        paths: Vec<PathBuf>,
        next: AtomicUsize,
        probed: AtomicUsize,
        cold: AtomicBool,
        stop: AtomicBool,
    }

    impl Shared {
        pub(crate) fn stop(&self) {
            self.stop.store(true, Relaxed);
        }

        fn run(self: Arc<Self>) {
            while !self.stop.load(Relaxed) {
                let Some(path) = self.paths.get(self.next.fetch_add(1, Relaxed)) else {
                    break;
                };
                let Some(thin) = self.advise(path) else {
                    continue;
                };
                for member in thin_members(path, &thin) {
                    if self.stop.load(Relaxed) {
                        return;
                    }
                    self.advise(&member);
                }
            }
        }

        /// Read `path` ahead unless it is cached. Returns the archive's bytes
        /// when it is a thin archive, whose members are read ahead next.
        fn advise(self: &Arc<Self>, path: &Path) -> Option<Vec<u8>> {
            // Opening a FIFO here would release its writer, and leave the
            // link's own open waiting for another.
            if !path.is_file() {
                return None;
            }
            let file = std::fs::File::open(path).ok()?;
            // Probing reads the magic without waiting: reading it outright
            // would page in a cold file's start, and it would look cached.
            let mut magic = [0u8; 8];
            let read = preadv2(&file, &mut [IoSliceMut::new(&mut magic)], 0, ReadWriteFlags::NOWAIT);
            if read.is_ok() {
                if self.probed.fetch_add(1, Relaxed) + 1 >= WARM_PROBES && !self.cold.load(Relaxed) {
                    self.stop();
                }
                return (magic == *bald_ar::THIN_MAGIC).then(|| std::fs::read(path).ok()).flatten();
            }
            // A filesystem without RWF_NOWAIT says nothing about the cache.
            if read != Err(Errno::AGAIN) {
                return None;
            }
            use nix::fcntl::{PosixFadviseAdvice::POSIX_FADV_WILLNEED, posix_fadvise};
            let _ = posix_fadvise(&file, 0, 0, POSIX_FADV_WILLNEED);
            if !self.cold.swap(true, Relaxed) {
                for _ in 1..WIDTH {
                    let shared = self.clone();
                    // Advice only: a system out of threads goes without.
                    let _ = std::thread::Builder::new().spawn(move || shared.run());
                }
            }
            // Only a name says a cold file may be an archive without waiting
            // for its bytes; an object's advice must not block the thread.
            if path.extension().is_some_and(|extension| extension == "a") {
                let data = std::fs::read(path).ok()?;
                return data.starts_with(bald_ar::THIN_MAGIC).then_some(data);
            }
            None
        }
    }

    pub(crate) fn start(paths: Vec<PathBuf>) -> Arc<Shared> {
        let shared = Arc::new(Shared {
            paths,
            next: AtomicUsize::new(0),
            probed: AtomicUsize::new(0),
            cold: AtomicBool::new(false),
            stop: AtomicBool::new(false),
        });
        let probe = shared.clone();
        let _ = std::thread::Builder::new().spawn(move || probe.run());
        shared
    }

    /// The member files thin archive `data`, read from `path`, names,
    /// relative to the archive's directory.
    pub(crate) fn thin_members(path: &Path, data: &[u8]) -> Vec<PathBuf> {
        let directory = path.parent().unwrap_or(Path::new("."));
        let mut members = Vec::new();
        let mut long_names: &[u8] = &[];
        let mut at = bald_ar::THIN_MAGIC.len();
        while let Ok(header) = bald_ar::Header::at(data, at) {
            let Some(size) = bald_ar::decimal_field(header.size_field()) else {
                break;
            };
            let name = header.name_field();
            let body = header.body_start();
            // Symbol tables and the long-name table are stored inline; members
            // are not.
            let inline = name.starts_with(b"/ ") || name.starts_with(b"/SYM64/") || name.starts_with(b"/<ECSYMBOLS>/");
            if name.starts_with(b"// ") {
                long_names = bald_ar::member_body(data, body, size).unwrap_or(&[]);
            }
            if inline || name.starts_with(b"// ") {
                let Some(next) = bald_ar::next_member(body, size) else {
                    break;
                };
                at = next;
                continue;
            }
            if let Some(member) = bald_ar::gnu_member_name(name, long_names) {
                members.push(directory.join(std::ffi::OsStr::from_bytes(member)));
            }
            let Some(next) = bald_ar::align2(body) else {
                break;
            };
            at = next;
        }
        members
    }
}

#[cfg(all(test, target_os = "linux"))]
mod tests {
    use super::linux::thin_members;

    fn header(name: &[u8], size: usize) -> Vec<u8> {
        let mut header = format!("{:<16}{:<32}{:<10}`\n", "", "", size).into_bytes();
        header[..name.len()].copy_from_slice(name);
        header
    }

    #[test]
    fn thin_archives_name_their_members_relative_to_their_directory() {
        let dir = tempfile::tempdir().unwrap();
        let long = b"objects/a_long_member_name.o/\n";
        let mut thin = b"!<thin>\n".to_vec();
        thin.extend(header(b"/", 4));
        thin.extend(b"\0\0\0\0");
        thin.extend(header(b"//", long.len()));
        thin.extend(long);
        thin.extend(header(b"/0", 1234));
        thin.extend(header(b"short.o/", 99));
        assert_eq!(
            thin_members(&dir.path().join("lib.a"), &thin),
            [dir.path().join("objects/a_long_member_name.o"), dir.path().join("short.o")]
        );
    }

    /// A reader of the FIFO would let a writer open it.
    #[test]
    fn readahead_leaves_fifos_to_the_link() {
        use std::os::unix::fs::OpenOptionsExt;
        let dir = tempfile::tempdir().unwrap();
        let fifo = dir.path().join("fifo");
        nix::unistd::mkfifo(&fifo, nix::sys::stat::Mode::S_IRWXU).unwrap();
        let readahead = super::start(vec![fifo.clone(); super::MIN_INPUTS]);
        for _ in 0..20 {
            std::thread::sleep(std::time::Duration::from_millis(5));
            let writer = std::fs::OpenOptions::new().write(true).custom_flags(nix::libc::O_NONBLOCK).open(&fifo);
            assert_eq!(writer.unwrap_err().raw_os_error(), Some(nix::libc::ENXIO));
        }
        drop(readahead);
    }

    #[test]
    fn readahead_of_cached_inputs_stops_by_itself() {
        let dir = tempfile::tempdir().unwrap();
        let paths: Vec<_> = (0..super::MIN_INPUTS)
            .map(|i| {
                let path = dir.path().join(format!("{i}.o"));
                std::fs::write(&path, b"cached").unwrap();
                path
            })
            .collect();
        drop(super::start(paths));
    }
}
