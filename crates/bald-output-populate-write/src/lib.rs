//! Keep a background page-preparation job with the mapping it operates on.
use memmap2::MmapMut;
use std::io;
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, Ordering};
use std::thread::JoinHandle;

pub enum Plan {
    /// Only the suffix that metadata writers will overwrite.
    Tail(usize),
    /// Visit stored extents after the content boundary first. Skip complete
    /// chunks of space reserved for growth.
    Stored { content_end: usize, stored: Vec<(usize, usize)>, rooms: Vec<(usize, usize)> },
}

/// A writer may change the bytes while the kernel prefaults pages, but it
/// cannot resize or unmap the region until the worker is joined.
pub struct PopulatingMap {
    // Field drop order matters on errors and unwinds.
    worker: Option<Worker>,
    map: MmapMut,
    len: usize,
}

impl PopulatingMap {
    pub fn new(map: MmapMut, len: usize, plan: Option<Plan>) -> Self {
        #[cfg(target_os = "linux")]
        if let Some(plan) = plan {
            return Self::start(map, len, plan, Arc::new(AtomicBool::new(false)));
        }
        #[cfg(not(target_os = "linux"))]
        let _ = plan;
        Self { worker: None, map, len }
    }

    #[cfg(target_os = "linux")]
    fn start(map: MmapMut, len: usize, plan: Plan, stop: Arc<AtomicBool>) -> Self {
        assert!(len <= map.len());
        let cancel = stop.clone();
        let base = map.as_ptr() as usize;
        // Without a thread, the writer faults the pages itself.
        let populate = std::thread::Builder::new().spawn(move || {
            plan.visit(len, &cancel, |offset, size| {
                // SAFETY: visit clips each chunk to len. The owner joins
                // us before moving out or dropping the mapping. This
                // advice changes page residency without touching bytes.
                unsafe {
                    libc::madvise((base + offset) as *mut _, size, libc::MADV_POPULATE_WRITE);
                }
            });
        });
        let worker = populate.ok().map(|handle| Worker { stop, handle: Some(handle) });
        Self { worker, map, len }
    }

    pub fn has_worker(&self) -> bool {
        self.worker.is_some()
    }

    pub fn bytes_mut(&mut self) -> &mut [u8] {
        &mut self.map[..self.len]
    }

    /// Stop preparing new chunks and wait for the in-flight advice to return
    /// before giving the caller the resizable mapping.
    pub fn finish(mut self) -> io::Result<MmapMut> {
        if let Some(worker) = &mut self.worker {
            worker.join()?;
        }
        Ok(self.map)
    }
}

struct Worker {
    stop: Arc<AtomicBool>,
    handle: Option<JoinHandle<()>>,
}

impl Worker {
    fn join(&mut self) -> io::Result<()> {
        if let Some(handle) = self.handle.take() {
            self.stop.store(true, Ordering::Relaxed);
            handle.join().map_err(|_| io::Error::other("output population worker panicked"))?;
        }
        Ok(())
    }
}

impl Drop for Worker {
    fn drop(&mut self) {
        let _ = self.join();
    }
}

#[cfg(target_os = "linux")]
impl Plan {
    fn visit(&self, len: usize, stop: &AtomicBool, mut populate: impl FnMut(usize, usize)) {
        const CHUNK: usize = 2 << 20;
        let floor = |offset: usize| offset - offset % page_size();
        let mut run = |from: usize, to: usize, rooms: &[(usize, usize)]| {
            let mut offset = from;
            while offset < to {
                if stop.load(Ordering::Relaxed) {
                    return false;
                }
                let size = CHUNK.min(to - offset);
                if !rooms.iter().any(|&(start, end)| start <= offset && offset + size <= end) {
                    populate(offset, size);
                }
                offset += size;
            }
            true
        };
        match self {
            Plan::Tail(tail) => {
                run(floor(*tail), len, &[]);
            }
            Plan::Stored { content_end, stored, rooms } => {
                let split = floor(*content_end).min(len);
                for (from, to) in [(split, len), (0, split)] {
                    for &(start, end) in stored {
                        if !run(start.max(from), end.min(to), rooms) {
                            return;
                        }
                    }
                }
            }
        }
    }
}

#[cfg(all(test, target_os = "linux"))]
mod tests;

/// The system page size, at least 1.
#[cfg(unix)]
pub fn page_size() -> usize {
    bald_memory_advice::pages::page_size().max(1)
}

/// The system page size, at least 1.
#[cfg(windows)]
pub fn page_size() -> usize {
    use windows_sys::Win32::System::SystemInformation::{GetSystemInfo, SYSTEM_INFO};
    let mut information = SYSTEM_INFO::default();
    // SAFETY: GetSystemInfo fills the supplied record.
    unsafe { GetSystemInfo(&mut information) };
    (information.dwPageSize as usize).max(1)
}
