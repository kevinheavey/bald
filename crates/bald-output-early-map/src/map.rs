//! The mapping itself; see the crate documentation.

use std::sync::Arc;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};

/// File offsets of views, and so piece boundaries, are multiples of this.
const GRANULARITY: usize = 64 << 10;
/// Address space reserved for the file's growth.
const SPAN: usize = 64 << 30;
const CHUNK: usize = 2 << 20;

pub struct EarlyMap {
    // Declaration order also releases the views before closing the file
    // when a link is abandoned without calling into_file.
    mapping: Mapping,
    file: std::fs::File,
}

struct Mapping {
    base: usize,
    /// Bytes of the file mapped so far, from offset 0.
    mapped: usize,
    views: Vec<usize>,
    stop: Arc<AtomicBool>,
    helpers: Vec<std::thread::JoinHandle<()>>,
    /// Bytes the helpers faulted in, for `--stats`.
    faulted: Arc<AtomicUsize>,
}

impl EarlyMap {
    /// Reserve address space for `file`, a fresh empty output, or give the
    /// file back when that fails.
    pub fn new(file: std::fs::File) -> Result<Self, std::fs::File> {
        use windows_sys::Win32::System::Memory::{MEM_RESERVE, MEM_RESERVE_PLACEHOLDER, PAGE_NOACCESS, VirtualAlloc2};
        // SAFETY: reserves fresh address space of this process.
        let base = unsafe {
            VirtualAlloc2(
                std::ptr::null_mut(),
                std::ptr::null(),
                SPAN,
                MEM_RESERVE | MEM_RESERVE_PLACEHOLDER,
                PAGE_NOACCESS,
                std::ptr::null_mut(),
                0,
            )
        } as usize;
        if base == 0 {
            return Err(file);
        }
        Ok(Self {
            file,
            mapping: Mapping {
                base,
                mapped: 0,
                views: Vec::new(),
                stop: Arc::new(AtomicBool::new(false)),
                helpers: Vec::new(),
                faulted: Arc::new(AtomicUsize::new(0)),
            },
        })
    }

    /// The file is at least `lower` bytes: map up to it (rounded down to a
    /// view boundary) and fault the new pages in on `helpers` threads.
    pub fn grow(&mut self, lower: usize, helpers: usize) -> std::io::Result<()> {
        let end = lower.min(SPAN) & !(GRANULARITY - 1);
        if end <= self.mapping.mapped {
            return Ok(());
        }
        let start = self.mapping.mapped;
        self.mapping.map(&self.file, end)?;
        let range = Arc::new(AtomicUsize::new(start));
        for _ in 0..helpers {
            let (range, stop, faulted, base) =
                (range.clone(), self.mapping.stop.clone(), self.mapping.faulted.clone(), self.mapping.base);
            let helper = std::thread::Builder::new().spawn(move || {
                bald_execution::lower_thread_priority();
                loop {
                    let from = range.fetch_add(CHUNK, Ordering::Relaxed);
                    if from >= end {
                        return;
                    }
                    for page in (from..(from + CHUNK).min(end)).step_by(4096) {
                        if stop.load(Ordering::Relaxed) {
                            return;
                        }
                        // SAFETY: inside a view of the file, which holds
                        // zeros and which no writer touches until `finish`
                        // has joined this thread.
                        unsafe { ((base + page) as *mut u8).write_volatile(0) };
                    }
                    faulted.fetch_add((from + CHUNK).min(end) - from, Ordering::Relaxed);
                }
            });
            // Without its helpers, the writer faults the pages itself.
            self.mapping.helpers.extend(helper);
        }
        Ok(())
    }

    /// The whole file, sized `size`, once the helpers have stopped; `None`
    /// when `size` is below what is mapped (the caller writes another way).
    pub fn finish(&mut self, size: usize) -> std::io::Result<Option<&mut [u8]>> {
        self.mapping.stop_helpers();
        if size < self.mapping.mapped || size > SPAN {
            return Ok(None);
        }
        if size > self.mapping.mapped {
            self.mapping.map(&self.file, size)?;
        }
        // SAFETY: views cover [base, base + size) contiguously, and this
        // borrow of self keeps them mapped.
        Ok(Some(unsafe { std::slice::from_raw_parts_mut(self.mapping.base as *mut u8, size) }))
    }

    /// Bytes the helpers faulted in.
    pub fn faulted(&self) -> usize {
        self.mapping.faulted.load(Ordering::Relaxed)
    }

    /// The views alone: an output keeps them until the process exits, and
    /// must not stay open for writing (see `bald_output_windows_map::View`).
    pub fn into_views(self) -> impl Send + use<> {
        self.mapping
    }

    /// Unmap everything and return the file, whatever length it now has.
    pub fn into_file(self) -> std::fs::File {
        drop(self.mapping);
        self.file
    }

    /// Stop and join the helpers; `finish` does so too.
    pub fn stop_helpers(&mut self) {
        self.mapping.stop_helpers();
    }
}

impl Mapping {
    fn stop_helpers(&mut self) {
        self.stop.store(true, Ordering::Relaxed);
        if self.helpers.iter().any(|helper| !helper.is_finished()) {
            // A below-normal helper sees the stop only once it runs.
            bald_execution::raise_lowered_threads();
        }
        for helper in self.helpers.drain(..) {
            let _ = helper.join();
        }
    }

    /// Extend the file to `end` and map [mapped, end) right after the views.
    fn map(&mut self, file: &std::fs::File, end: usize) -> std::io::Result<()> {
        use std::os::windows::io::{AsRawHandle as _, FromRawHandle as _, OwnedHandle};
        use windows_sys::Win32::System::Memory::{
            CreateFileMappingW, MEM_PRESERVE_PLACEHOLDER, MEM_RELEASE, MEM_REPLACE_PLACEHOLDER, MapViewOfFile3,
            PAGE_READWRITE, VirtualFree,
        };
        use windows_sys::Win32::System::Threading::GetCurrentProcess;
        let start = self.mapped;
        file.set_len(end as u64)?;
        let at = self.base + start;
        let error = || Err(std::io::Error::last_os_error());
        // SAFETY: splits [at, at + len) off the placeholder this map reserved,
        // which starts at `at`: every earlier piece was split off before it.
        if unsafe { VirtualFree(at as *mut _, end - start, MEM_RELEASE | MEM_PRESERVE_PLACEHOLDER) } == 0 {
            return error();
        }
        // SAFETY: a section of this file at its new length; it lives while a
        // view of it does, so the handle can close once the view exists.
        let section = unsafe {
            let section =
                CreateFileMappingW(file.as_raw_handle() as _, std::ptr::null(), PAGE_READWRITE, 0, 0, std::ptr::null());
            if section.is_null() {
                return error();
            }
            OwnedHandle::from_raw_handle(section)
        };
        // SAFETY: the view replaces exactly the placeholder split above, at a
        // GRANULARITY-aligned file offset within the section.
        let view = unsafe {
            MapViewOfFile3(
                section.as_raw_handle(),
                GetCurrentProcess(),
                at as *const _,
                start as u64,
                end - start,
                MEM_REPLACE_PLACEHOLDER,
                PAGE_READWRITE,
                std::ptr::null_mut(),
                0,
            )
        };
        if view.Value.is_null() {
            return error();
        }
        self.views.push(at);
        self.mapped = end;
        Ok(())
    }
}

impl Drop for Mapping {
    fn drop(&mut self) {
        use windows_sys::Win32::System::Memory::{
            MEM_RELEASE, MEMORY_MAPPED_VIEW_ADDRESS, UnmapViewOfFile, VirtualFree,
        };
        self.stop_helpers();
        for view in self.views.drain(..) {
            // SAFETY: a view this map created.
            unsafe { UnmapViewOfFile(MEMORY_MAPPED_VIEW_ADDRESS { Value: view as *mut _ }) };
        }
        if self.mapped < SPAN {
            // SAFETY: the placeholder left after the views, which this map reserved.
            unsafe { VirtualFree((self.base + self.mapped) as *mut _, 0, MEM_RELEASE) };
        }
    }
}
