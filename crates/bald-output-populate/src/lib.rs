pub mod preparation;

use bald_par::{Condvar, Mutex};
use memmap2::MmapMut;
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};

/// Reservations at least this large may grow past their estimate.
pub const GROWABLE_MIN: usize = 2 << 30;
/// Address space mapped for a growable reservation; only the file's length
/// is ever touched.
pub const GROWABLE_SPAN: usize = 64 << 30;

// The Loom test compiles this same controller with instrumented synchronization.
include!("control.rs");

/// Shrink a growable mapping to the file it maps, in place: the prepared
/// pages stay mapped. Other mappings are returned as they are.
pub fn fit_to_file(control: &Control, map: MmapMut) -> MmapMut {
    #[cfg(target_os = "linux")]
    if let Some(file_len) = control.file_len() {
        let mut map = map;
        // SAFETY: the preparing workers have joined; no views of the
        // mapping's bytes are live, and shrinking never moves it.
        let _ = unsafe { map.remap(file_len, memmap2::RemapOptions::new()) };
        return map;
    }
    #[cfg(not(target_os = "linux"))]
    let _ = control;
    map
}

/// The data the file holds in `start..end`, as its file system reports it
/// (dirty pages of a mapping included); `None` where it cannot say.
#[cfg(target_os = "linux")]
pub fn stored_extents(file: &std::fs::File, start: usize, end: usize) -> Option<Vec<(usize, usize)>> {
    use nix::{
        errno::Errno,
        unistd::{Whence, lseek},
    };
    let (first, last) = (libc::off_t::try_from(start).ok()?, libc::off_t::try_from(end).ok()?);
    let position = lseek(file, 0, Whence::SeekCur);
    let mut extents = Vec::new();
    let mut at = first;
    let complete = loop {
        let data = match lseek(file, at, Whence::SeekData) {
            Ok(data) => data,
            Err(Errno::ENXIO) => break true, // No more data in the file.
            Err(_) => break false,
        };
        if data >= last {
            break true;
        }
        let Ok(hole) = lseek(file, data, Whence::SeekHole) else { break false };
        if hole <= data {
            break false;
        }
        extents.push((data.max(first) as usize, hole.min(last) as usize));
        if hole >= last {
            break true;
        }
        at = hole;
    };
    if let Ok(position) = position {
        let _ = lseek(file, position, Whence::SeekSet);
    }
    complete.then_some(extents)
}

#[cfg(not(target_os = "linux"))]
pub fn stored_extents(_file: &std::fs::File, _start: usize, _end: usize) -> Option<Vec<(usize, usize)>> {
    None
}

static ZEROS: [u8; 4096] = [0; 4096];

pub fn start(
    file: std::fs::File,
    mut map: MmapMut,
    control: Arc<Control>,
    workers: usize,
    reused: bool,
) -> std::thread::JoinHandle<(std::fs::File, MmapMut)> {
    let workers = bald_execution::helpers(workers);
    let page_size = page_size();
    let started = std::time::Instant::now();
    let deferred = control.deferred_start.load(Ordering::Relaxed);
    std::thread::spawn(move || {
        #[cfg(target_os = "linux")]
        if let reserve @ 1.. = control.reserve.load(Ordering::Acquire) {
            use nix::fcntl::{FallocateFlags, fallocate};
            if fallocate(&file, FallocateFlags::empty(), 0, reserve as libc::off_t).is_err() {
                control.failed.store(true, Ordering::Release);
                return (file, map);
            }
        }
        control.wait_for_start();
        if control.stopped() {
            return (file, map);
        }
        // Preserve the original rate clock for ordinary preparation. A
        // deferred worker's throughput excludes its intentional startup wait.
        let started = if deferred { std::time::Instant::now() } else { started };
        // The write stops a reused output's population when it starts and
        // waits for the chunks in flight: 2 MiB ones held ruff's write
        // 0.15-0.35 ms longer than 256 KiB ones.
        let chunk_bytes = if reused { 256 << 10 } else { 2 << 20 };
        let len = map.len();
        // What a reused output does not store (an `--incremental` link's
        // room after its debug sections) is not prepared: the next image
        // leaves it empty too, and a prepared page is one to write out.
        let stored = reused.then(|| stored_extents(&file, 0, len)).flatten();
        let stored = stored.as_deref();
        let address = map.as_mut_ptr() as usize;
        let next = AtomicUsize::new(0);
        std::thread::scope(|scope| {
            for index in 0..workers {
                let next = &next;
                let control = &control;
                let empty = move |off: usize, end: usize| {
                    stored.is_some_and(|stored| {
                        let after = stored.partition_point(|&(_, stop)| stop <= off);
                        stored.get(after).is_none_or(|&(start, _)| start >= end)
                    })
                };
                scope.spawn(move || {
                    let mut slot = bald_execution::HelperSlot::new(index);
                    loop {
                        if control.stopped() {
                            break;
                        }
                        let off = next.load(Ordering::Relaxed);
                        if off >= len {
                            break;
                        }
                        if !slot.acquire() {
                            continue;
                        }
                        if off >= control.end.load(Ordering::Acquire)
                            && control.requested.load(Ordering::Acquire) > control.end.load(Ordering::Acquire)
                        {
                            control.extend();
                        }
                        let bound = control.limit.load(Ordering::Acquire).min(control.end.load(Ordering::Acquire));
                        let hold = control.fast_hold.limit();
                        if off >= hold && !reused {
                            // Decide once: a paused worker's rate only falls.
                            let rate = hold as f64 / started.elapsed().as_secs_f64();
                            if rate < control.fast_rate.swap(0, Ordering::Relaxed) as f64 {
                                control.fast_hold.release();
                                control.notify_progress();
                            }
                        }
                        if off >= bound.min(if reused { FastHold::RELEASED } else { hold }) {
                            slot.release();
                            control.wait_for_progress(off, reused);
                            continue;
                        }
                        if next.compare_exchange_weak(off, off + chunk_bytes, Ordering::Relaxed, Ordering::Relaxed).is_err() {
                            continue;
                        }
                        // Never past the file: a chunk claimed below its end
                        // stops there, rather than at a page it does not back.
                        let end = (off + chunk_bytes).min(len).min(control.end.load(Ordering::Acquire));
                        // Nor is what it stores as zeros: room an earlier
                        // link cleared, or that something read since.
                        // SAFETY: inside the mapping, which nothing writes
                        // until these workers join.
                        let zeros = || unsafe { std::slice::from_raw_parts((address + off) as *const u8, end - off) };
                        // (A page at a time against one of zeros: byte by
                        // byte, 43 MiB of room took 59 ms of a link's cores.)
                        let clear = || zeros().chunks(ZEROS.len()).all(|page| *page == ZEROS[..page.len()]);
                        if reused && (empty(off, end) || clear()) {
                            continue;
                        }
                        if reused {
                            #[cfg(target_os = "linux")]
                            // SAFETY: the map remains owned by this thread until
                            // all workers join. Advice preserves existing bytes;
                            // disjoint chunks stay inside the file mapping.
                            unsafe {
                                libc::madvise((address + off) as *mut _, end - off, libc::MADV_POPULATE_WRITE);
                            }
                        } else {
                            let mut page = off;
                            while page < end {
                                if page != off && (page - off).is_multiple_of(64 << 10) && control.stopped() {
                                    break;
                                }
                                // SAFETY: a newly extended file contains zero;
                                // the queue gives each worker disjoint pages and
                                // the mapping is not exposed until they join.
                                unsafe {
                                    ((address + page) as *mut u8).write_volatile(0);
                                }
                                page += page_size;
                            }
                        }
                    }
                });
            }
        });
        (file, map)
    })
}

#[cfg(unix)]
fn page_size() -> usize {
    // SAFETY: sysconf takes no pointers.
    unsafe { libc::sysconf(libc::_SC_PAGESIZE) }.max(1) as usize
}

#[cfg(windows)]
pub fn page_size() -> usize {
    use windows_sys::Win32::System::SystemInformation::{GetSystemInfo, SYSTEM_INFO};
    // SAFETY: GetSystemInfo fills the zeroed record it is given.
    let mut information = unsafe { std::mem::zeroed::<SYSTEM_INFO>() };
    unsafe { GetSystemInfo(&mut information) };
    (information.dwPageSize as usize).max(1)
}

/// Prefault only the suffix that metadata writers will overwrite.
///
/// # Safety
/// `address..address+len` must be a writable mapping retained until the
/// returned thread joins. `tail` must be in bounds. Advice changes page
/// preparation, not byte contents, and may overlap disjoint output writers.
pub unsafe fn spawn_tail_write(
    address: usize,
    len: usize,
    tail: usize,
    stop: Arc<AtomicBool>,
) -> std::thread::JoinHandle<()> {
    std::thread::spawn(move || {
        #[cfg(target_os = "linux")]
        {
            const CHUNK: usize = 2 << 20;
            let page = page_size();
            let mut offset = tail - tail % page;
            while offset < len {
                if stop.load(Ordering::Relaxed) {
                    break;
                }
                let size = CHUNK.min(len - offset);
                // SAFETY: the caller retains the writable mapping until join;
                // the rounded tail and each bounded chunk lie inside it.
                unsafe {
                    libc::madvise((address + offset) as *mut _, size, libc::MADV_POPULATE_WRITE);
                }
                offset += size;
            }
        }
        #[cfg(not(target_os = "linux"))]
        let _ = (address, len, tail, stop);
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::mpsc;
    use std::time::Duration;

    fn waiter(control: &Arc<Control>, off: usize, reused: bool) -> mpsc::Receiver<()> {
        let control = Arc::clone(control);
        let (done, receiver) = mpsc::channel();
        std::thread::spawn(move || {
            control.wait_for_progress(off, reused);
            let _ = done.send(());
        });
        receiver
    }

    #[test]
    fn paused_workers_wait_for_a_new_limit_and_wake_on_stop() {
        let control = Arc::new(Control::new(0));
        let receiver = waiter(&control, 0, false);
        assert!(receiver.recv_timeout(Duration::from_millis(20)).is_err());
        control.settle_at(4096);
        receiver.recv_timeout(Duration::from_secs(2)).unwrap();
        let receivers: Vec<_> = (0..8).map(|_| waiter(&control, 4096, false)).collect();
        assert!(receivers[0].recv_timeout(Duration::from_millis(20)).is_err());
        control.stop();
        for receiver in receivers {
            receiver.recv_timeout(Duration::from_secs(2)).unwrap();
        }
    }

    thread_local! {
        static CHECKING: std::cell::Cell<Option<mpsc::Sender<()>>> = const { std::cell::Cell::new(None) };
    }

    // Called with the progress mutex held. Report only the first check
    // per thread, even if the condition variable wakes spuriously.
    pub(super) fn checking_predicate() {
        if let Some(tx) = CHECKING.take() {
            tx.send(()).unwrap();
        }
    }

    #[test]
    fn a_single_notification_releases_both_waiters() {
        const TIMEOUT: Duration = Duration::from_secs(5);
        for start in [true, false] {
            for stop in [true, false] {
                for early in [true, false] {
                    let control = Control::new(0);
                    let control = Arc::new(if start { control.with_deferred_start() } else { control });
                    let notify = || {
                        if stop {
                            control.stop();
                        } else if start {
                            control.resume();
                        } else {
                            control.settle_at(4096);
                        }
                    };
                    if early {
                        notify();
                    }
                    let (checking, entered) = mpsc::channel();
                    let (done, completed) = mpsc::channel();
                    for reused in [false, true] {
                        let control = control.clone();
                        let done = done.clone();
                        let checking = checking.clone();
                        std::thread::spawn(move || {
                            if !early {
                                CHECKING.set(Some(checking));
                            }
                            if start {
                                control.wait_for_start();
                            } else {
                                control.wait_for_progress(0, reused);
                            }
                            assert_eq!(control.stopped(), stop);
                            done.send(()).unwrap();
                        });
                    }
                    drop(done);
                    drop(checking);
                    if !early {
                        entered.recv_timeout(TIMEOUT).unwrap();
                        entered.recv_timeout(TIMEOUT).unwrap();
                        // Both predicates have run and released the lock into
                        // wait. A second notification could hide a lost wake.
                        control.progress.0.with(|_| ());
                        assert_eq!(completed.try_recv(), Err(mpsc::TryRecvError::Empty));
                        notify();
                    }
                    for _ in 0..2 {
                        completed
                            .recv_timeout(TIMEOUT)
                            .unwrap_or_else(|err| panic!("start={start}, stop={stop}, early={early}: {err}"));
                    }
                }
            }
        }
    }

    #[test]
    fn a_notification_racing_with_wait_is_never_lost() {
        for _ in 0..100 {
            let control = Arc::new(Control::new(0));
            let receiver = waiter(&control, 0, false);
            control.settle_at(4096);
            receiver.recv_timeout(Duration::from_secs(2)).unwrap();
        }
    }

    #[test]
    fn requested_growth_wakes_workers_at_the_old_file_end() {
        let file = tempfile::tempfile().unwrap();
        let control = Arc::new(Control::growable(8192, 0, file));
        let receiver = waiter(&control, 0, false);
        assert!(receiver.recv_timeout(Duration::from_millis(20)).is_err());
        control.grow_to(|| 8192);
        receiver.recv_timeout(Duration::from_secs(2)).unwrap();
        control.extend();
        assert_eq!(control.file_len(), Some(8192));
    }

    #[cfg(target_os = "linux")]
    #[test]
    fn extent_queries_restore_the_position_even_at_eof() {
        use std::io::{Seek, SeekFrom, Write};
        let mut file = tempfile::tempfile().unwrap();
        file.write_all(&[1; 4096]).unwrap();
        file.seek(SeekFrom::Start(17)).unwrap();
        assert_eq!(stored_extents(&file, 128, 512).unwrap(), [(128, 512)]);
        assert_eq!(file.stream_position().unwrap(), 17);
        assert!(stored_extents(&file, 4096, 8192).unwrap().is_empty());
        assert_eq!(file.stream_position().unwrap(), 17);
    }

    /// An `--incremental` image's room after its debug sections is a third
    /// of it: prepared, every link of it wrote that third out again.
    #[test]
    #[cfg(target_os = "linux")]
    fn a_reused_outputs_empty_room_is_not_prepared() {
        use std::os::unix::fs::FileExt as _;
        const MIB: usize = 1 << 20;
        let file = tempfile::tempfile().unwrap();
        file.set_len(24 * MIB as u64).unwrap();
        file.write_all_at(&[1; 4096], 0).unwrap();
        file.write_all_at(&[1; 4096], 20 * MIB as u64).unwrap();
        // SAFETY: the test's own file, mapped while nothing else holds it.
        let map = unsafe { MmapMut::map_mut(&file) }.unwrap();
        let (file, map) = start(file, map, Arc::new(Control::new(24 * MIB)), 2, true).join().unwrap();
        let stored = stored_extents(&file, 0, 24 * MIB).unwrap();
        assert!(stored.iter().any(|&(start, _)| start == 0) && stored.iter().any(|&(_, end)| end > 20 * MIB));
        assert!(stored.iter().all(|&(start, end)| end <= 4 * MIB || start >= 16 * MIB), "{stored:?}");
        assert_eq!((map[0], map[8 * MIB], map[20 * MIB]), (1, 0, 1));
    }

    #[test]
    fn fast_hold_requires_release_but_does_not_pause_reused_pages() {
        let control = Arc::new(Control::new(8192));
        control.hold_while_fast(4096, 1);
        waiter(&control, 4096, true).recv_timeout(Duration::from_secs(2)).unwrap();
        let receiver = waiter(&control, 4096, false);
        assert!(receiver.recv_timeout(Duration::from_millis(20)).is_err());
        control.settle_at(8192);
        receiver.recv_timeout(Duration::from_secs(2)).unwrap();
    }
}
