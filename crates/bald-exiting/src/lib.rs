//! Bald processes that have handed their link back and are tearing down.
//!
//! In fork mode a link's parent exits as soon as the output is complete,
//! while the process that linked releases its memory from several threads.
//! A link started right after it reads those threads as other runnable work
//! and caps its own workers: on a 4-CPU CI runner, back-to-back links took
//! one or two workers (91-115 ms) where four took 89 ms. Each tearing-down
//! process records its pid and thread count in a per-user table in shared
//! memory before it signals its parent, and leaves the table of links in
//! progress; a link's load snapshot subtracts the threads of those still
//! alive. A dead pid's entry counts for nothing.

/// Map the tables and fault the tearing-down table's page in for writing,
/// in a forked link process before its work starts, so that [`register`]
/// runs without a page fault. A fault takes the address-space lock, which a
/// finished link's teardown threads hold for long stretches: `register`
/// runs just before the build is told the link is done, and its first write
/// there waited ~9 ms on rustc's own link.
pub fn prepare() {
    #[cfg(target_os = "linux")]
    linux::prepare();
}

/// Record this process as tearing down, no longer a link in progress.
/// Every one of its threads counts: as the process exits, all of them run
/// (a 12-worker link left 11 runnable tasks), not only those that free its
/// memory.
pub fn register() {
    #[cfg(target_os = "linux")]
    linux::register();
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

/// Record this process as a link in progress, for [`other_links`].
/// Pool placement can register before the jobserver. A second call
/// from the same link must leave just one entry for other links to count.
pub fn register_linking() {
    #[cfg(target_os = "linux")]
    if linux::own_entries(linux::LINKING) == 0 {
        linux::register_in(linux::LINKING, 0);
    }
}

/// Other live Bald processes that registered as links ([`register_linking`]):
/// a build's links beside this one, as against other programs' work.
pub fn other_links() -> usize {
    #[cfg(target_os = "linux")]
    {
        linux::live(linux::LINKING).map_or(0, |(live, _)| live)
    }
    #[cfg(not(target_os = "linux"))]
    {
        0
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
        map: memmap2::MmapRaw,
    }

    /// The tables' names: processes tearing down, and links in progress.
    pub(super) const EXITING: &str = "exiting";
    pub(super) const LINKING: &str = "linking";

    impl Table {
        fn open_named(name: &str, create: bool) -> Option<Table> {
            use nix::fcntl::{OFlag, open};
            use nix::sys::stat::Mode;
            let uid = nix::unistd::getuid();
            // Unit tests use the real shared mappings, but other links on
            // the same runner must not be able to change their counts.
            #[cfg(test)]
            let name = format!("test-{}-{name}", std::process::id());
            let path = format!("/dev/shm/bald-{name}-{uid}");
            let mut flags = OFlag::O_RDWR | OFlag::O_CLOEXEC;
            flags.set(OFlag::O_CREAT, create);
            let fd = open(path.as_str(), flags, Mode::S_IRUSR | Mode::S_IWUSR).ok()?;
            // Both test tables stay mapped for this process's lifetime.
            #[cfg(test)]
            std::fs::remove_file(path).unwrap();
            Self::map(&fd, create)
        }

        fn map(fd: &impl std::os::fd::AsFd, create: bool) -> Option<Table> {
            // Only the creator may extend a short table. Never shrink an existing one.
            if nix::sys::stat::fstat(fd).ok()?.st_size < BYTES as libc::off_t {
                if !create {
                    return None;
                }
                nix::unistd::ftruncate(fd, BYTES as libc::off_t).ok()?;
            }
            let map = memmap2::MmapOptions::new().len(BYTES).map_raw(&fd.as_fd()).ok()?;
            Some(Table { map })
        }

        fn slots(&self) -> &[AtomicU64] {
            // SAFETY: the page-aligned shared mapping holds SLOTS words. It
            // outlives the slice, and all processes access the words atomically.
            unsafe { std::slice::from_raw_parts(self.map.as_ptr().cast(), SLOTS) }
        }
    }

    #[test]
    fn table_size_and_shared_updates() {
        let file = tempfile::tempfile().unwrap();
        assert!(Table::map(&file, false).is_none());
        assert_eq!(file.metadata().unwrap().len(), 0);
        let writer = Table::map(&file, true).unwrap();
        assert_eq!(file.metadata().unwrap().len(), BYTES as u64);
        let reader = Table::map(&file, false).unwrap();
        writer.slots()[SLOTS - 1].store(42, Ordering::Relaxed);
        drop(writer);
        assert_eq!(reader.slots()[SLOTS - 1].load(Ordering::Relaxed), 42);
        file.set_len(2 * BYTES as u64).unwrap();
        let larger = Table::map(&file, true).unwrap();
        assert_eq!(file.metadata().unwrap().len(), 2 * BYTES as u64);
        assert_eq!(larger.map.len(), BYTES);
    }

    /// `f` over table `name`: this process's lasting mapping of the
    /// tearing-down and linking tables (mapping takes the address-space
    /// lock, as faults do: see `prepare`), any other opened for the call.
    fn with_table<R, const CREATE: bool>(name: &str, f: impl FnOnce(&Table) -> R) -> Option<R> {
        static EXITING_TABLE: bald_par::Once<Option<Table>> = bald_par::Once::new();
        static LINKING_TABLE: bald_par::Once<Option<Table>> = bald_par::Once::new();
        let lasting = match name {
            EXITING => &EXITING_TABLE,
            LINKING => &LINKING_TABLE,
            _ => return Table::open_named(name, CREATE).as_ref().map(f),
        };
        lasting.get_or_init(|| Table::open_named(name, true)).as_ref().map(f)
    }

    pub(super) fn prepare() {
        // A write the table's readers cannot see: adding zero.
        with_table::<_, true>(EXITING, |table| table.slots()[0].fetch_add(0, Ordering::Relaxed));
        with_table::<_, true>(LINKING, |_| ());
    }

    fn alive(pid: u32) -> bool {
        use nix::{errno::Errno, sys::signal::kill, unistd::Pid};
        matches!(kill(Pid::from_raw(pid as libc::pid_t), None), Ok(()) | Err(Errno::EPERM))
    }

    pub(super) fn register() {
        register_in(EXITING, own_threads());
        // A tearing-down process links nothing: a link started now that
        // still counted it would keep to the idle CPUs as beside a build's
        // other links (4 of 16 workers after a 12-worker link).
        with_table::<_, false>(LINKING, |table| {
            let me = u64::from(std::process::id());
            for slot in table.slots() {
                let entry = slot.load(Ordering::Relaxed);
                if entry >> 32 == me {
                    let _ = slot.compare_exchange(entry, 0, Ordering::AcqRel, Ordering::Relaxed);
                }
            }
        });
    }

    /// This process's threads (`/proc/self/stat`'s twentieth field).
    fn own_threads() -> usize {
        let text = std::fs::read_to_string("/proc/self/stat").unwrap_or_default();
        // "pid (name) S ...": the fields after the last ')' start at the third.
        let threads = text.rsplit_once(')').and_then(|(_, rest)| rest.split_whitespace().nth(17)?.parse().ok());
        threads.unwrap_or(1)
    }

    pub(super) fn own_entries(name: &str) -> usize {
        let me = u64::from(std::process::id());
        with_table::<_, true>(name, |table| {
            table.slots().iter().filter(|slot| slot.load(Ordering::Relaxed) >> 32 == me).count()
        })
        .unwrap_or(0)
    }

    pub(super) fn register_in(name: &str, threads: usize) {
        let entry = (u64::from(std::process::id()) << 32) | threads.min(u32::MAX as usize) as u64;
        with_table::<_, true>(name, |table| {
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
        });
    }

    #[cfg(test)]
    pub(super) fn insert_child(name: &str, pid: u32, threads: u64) {
        with_table::<_, true>(name, |table| {
            let entry = (u64::from(pid) << 32) | threads;
            let free = table.slots().iter().find(|slot| slot.load(Ordering::Relaxed) == 0).expect("a free slot");
            free.store(entry, Ordering::Release);
        })
        .expect("a writable /dev/shm");
    }

    pub(super) fn tearing_down() -> Option<usize> {
        let Some((live, threads)) = live(EXITING) else { return Some(0) };
        (live <= super::FEW).then_some(threads)
    }

    /// Other live processes of table `name`, and their threads. A dead
    /// pid's slot is freed as it is passed.
    pub(super) fn live(name: &str) -> Option<(usize, usize)> {
        with_table::<_, false>(name, live_in)
    }

    fn live_in(table: &Table) -> (usize, usize) {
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
                threads += (entry & u64::from(u32::MAX)) as usize;
            } else {
                let _ = slot.compare_exchange(entry, 0, Ordering::AcqRel, Ordering::Relaxed);
            }
        }
        (live, threads)
    }
}

#[cfg(all(test, target_os = "linux"))]
mod tests {
    // Cargo can run all three tests under one PID. A call to register()
    // removes every linking entry for that PID, including another test's.
    static PROCESS: bald_par::Mutex<()> = bald_par::Mutex::new(());

    fn while_alive<T>(name: &str, threads: u64, count: impl FnOnce() -> T) -> T {
        let mut child = std::process::Command::new("sleep").arg("5").spawn().unwrap();
        super::linux::insert_child(name, child.id(), threads);
        let live = count();
        child.kill().unwrap();
        child.wait().unwrap();
        live
    }

    #[test]
    fn a_live_process_counts_and_a_dead_one_does_not() {
        PROCESS.with(|_| {
            super::register();
            assert_eq!(super::tearing_down(), Some(0));
            assert_eq!(while_alive(super::linux::EXITING, 2, super::tearing_down), Some(2));
            assert_eq!(super::tearing_down(), Some(0));
        });
    }

    #[test]
    fn a_tearing_down_process_is_no_longer_a_link() {
        PROCESS.with(|_| {
            super::register_linking();
            super::register_linking();
            assert_eq!(super::linux::own_entries(super::linux::LINKING), 1);
            super::register();
            assert_ne!(super::linux::own_entries(super::linux::EXITING), 0);
            assert_eq!(super::linux::own_entries(super::linux::LINKING), 0);
        });
    }

    #[test]
    fn other_live_links_count_and_this_one_does_not() {
        PROCESS.with(|_| {
            super::register_linking();
            assert_eq!(super::other_links(), 0);
            assert_eq!(while_alive(super::linux::LINKING, 0, super::other_links), 1);
            assert_eq!(super::other_links(), 0);
        });
    }
}
