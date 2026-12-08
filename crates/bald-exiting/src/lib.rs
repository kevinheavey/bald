//! Bald processes that have handed their link back and are tearing down.
//!
//! In fork mode a link's parent exits as soon as the output is complete,
//! while the process that linked releases its memory from several threads.
//! A link started right after it reads those threads as other runnable work
//! and caps its own workers: on a 4-CPU CI runner, back-to-back links took
//! one or two workers (91-115 ms) where four took 89 ms. Each tearing-down
//! process records its pid and thread count in a per-user table in shared
//! memory before it signals its parent; a link's load snapshot subtracts the
//! threads of those still alive. A dead pid's entry counts for nothing.

/// Record this process as tearing down with `threads` busy threads.
pub fn register(threads: usize) {
    #[cfg(target_os = "linux")]
    linux::register(threads);
    #[cfg(not(target_os = "linux"))]
    let _ = threads;
}

/// The busy threads of other live Bald processes that are tearing down, or
/// `None` when more than [`FEW`] are: then links run side by side, as in a
/// parallel build, whose load counts them as the competition they are.
pub fn tearing_down() -> Option<usize> {
    #[cfg(target_os = "linux")]
    {
        linux::tearing_down()
    }
    #[cfg(not(target_os = "linux"))]
    {
        Some(0)
    }
}

/// The most tearing-down processes a link discounts. One or two are the
/// links just before it; more run beside it.
pub const FEW: usize = 2;

#[cfg(target_os = "linux")]
mod linux {
    use std::sync::atomic::{AtomicU64, Ordering};

    const SLOTS: usize = 64;
    const BYTES: usize = SLOTS * 8;

    /// A slot holds `pid << 32 | threads`; zero is free.
    pub(super) struct Table {
        slots: *const AtomicU64,
    }

    impl Table {
        fn open(create: bool) -> Option<Table> {
            // SAFETY: getuid cannot fail.
            let uid = unsafe { libc::getuid() };
            let path = std::ffi::CString::new(format!("/dev/shm/bald-exiting-{uid}")).ok()?;
            let flags = libc::O_RDWR | libc::O_CLOEXEC | if create { libc::O_CREAT } else { 0 };
            // SAFETY: a NUL-terminated path; the descriptor is closed below.
            let fd = unsafe { libc::open(path.as_ptr(), flags, 0o600) };
            if fd < 0 {
                return None;
            }
            // Only the creator's size can be short; ftruncate never shrinks it.
            let mut stat = std::mem::MaybeUninit::<libc::stat>::uninit();
            // SAFETY: `fd` is open and `stat` has room for the result.
            let sized = unsafe { libc::fstat(fd, stat.as_mut_ptr()) } == 0
                && (unsafe { stat.assume_init() }.st_size as usize >= BYTES
                    || create && unsafe { libc::ftruncate(fd, BYTES as libc::off_t) } == 0);
            let map = if sized {
                // SAFETY: a shared mapping of the table's first BYTES bytes.
                unsafe {
                    libc::mmap(std::ptr::null_mut(), BYTES, libc::PROT_READ | libc::PROT_WRITE, libc::MAP_SHARED, fd, 0)
                }
            } else {
                libc::MAP_FAILED
            };
            // SAFETY: the mapping, if any, outlives the descriptor.
            unsafe { libc::close(fd) };
            (map != libc::MAP_FAILED).then(|| Table { slots: map.cast() })
        }

        fn slots(&self) -> &[AtomicU64] {
            // SAFETY: the mapping holds SLOTS 8-byte words, page-aligned.
            unsafe { std::slice::from_raw_parts(self.slots, SLOTS) }
        }
    }

    impl Drop for Table {
        fn drop(&mut self) {
            // SAFETY: the mapping created in `open`.
            unsafe { libc::munmap(self.slots.cast_mut().cast(), BYTES) };
        }
    }

    fn alive(pid: u32) -> bool {
        // SAFETY: signal 0 only checks that the process exists.
        let sent = unsafe { libc::kill(pid as libc::pid_t, 0) } == 0;
        sent || std::io::Error::last_os_error().raw_os_error() == Some(libc::EPERM)
    }

    pub(super) fn register(threads: usize) {
        let Some(table) = Table::open(true) else { return };
        let entry = (u64::from(std::process::id()) << 32) | threads.min(u32::MAX as usize) as u64;
        // A free slot first, without a syscall; reclaim a dead pid's only
        // when none is (readers free them as they pass).
        for reclaim in [false, true] {
            for slot in table.slots() {
                let current = slot.load(Ordering::Relaxed);
                if (current == 0 || reclaim && !alive((current >> 32) as u32))
                    && slot.compare_exchange(current, entry, Ordering::AcqRel, Ordering::Relaxed).is_ok()
                {
                    return;
                }
            }
        }
    }

    #[cfg(test)]
    pub(super) fn table_for_test() -> Table {
        Table::open(true).expect("a writable /dev/shm")
    }

    #[cfg(test)]
    impl Table {
        pub(super) fn insert(&self, pid: u32, threads: u64) {
            let entry = (u64::from(pid) << 32) | threads;
            let free = self.slots().iter().find(|slot| slot.load(Ordering::Relaxed) == 0).expect("a free slot");
            free.store(entry, Ordering::Release);
        }
    }

    pub(super) fn tearing_down() -> Option<usize> {
        let Some(table) = Table::open(false) else { return Some(0) };
        let me = std::process::id();
        let (mut threads, mut live) = (0, 0);
        for slot in table.slots() {
            let entry = slot.load(Ordering::Acquire);
            let pid = (entry >> 32) as u32;
            if entry == 0 || pid == me {
                continue;
            }
            if alive(pid) {
                live += 1;
                if live > super::FEW {
                    return None;
                }
                threads += (entry & u64::from(u32::MAX)) as usize;
            } else {
                let _ = slot.compare_exchange(entry, 0, Ordering::AcqRel, Ordering::Relaxed);
            }
        }
        Some(threads)
    }
}

#[cfg(all(test, target_os = "linux"))]
mod tests {
    #[test]
    fn a_live_process_counts_and_a_dead_one_does_not() {
        // This process's own entry is never counted by itself.
        super::register(3);
        let before = super::tearing_down();
        // A child that registers and stays alive is counted; once reaped, not.
        let mut child = std::process::Command::new("sleep").arg("5").spawn().unwrap();
        let pid = child.id();
        let table = super::linux::table_for_test();
        table.insert(pid, 2);
        assert_eq!(super::tearing_down(), before.map(|threads| threads + 2));
        child.kill().unwrap();
        child.wait().unwrap();
        assert_eq!(super::tearing_down(), before);
    }
}
