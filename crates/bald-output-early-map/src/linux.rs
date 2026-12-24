//! Linux: map a growing output file once, and fault its pages in on helper
//! threads as a lower bound on its size rises.
//!
//! A mapping may reach past the end of its file, so one of [`SPAN`] serves
//! every size: growing only sets the file's length. The helpers populate
//! pages with `MADV_POPULATE_WRITE`, which never changes their bytes.

use std::sync::Arc;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};

/// The largest PDB is 16 GiB (`bald_pdb_msf_write`).
const SPAN: usize = 16 << 30;
/// Populated at a time: what stopping may have to wait for.
const CHUNK: usize = 8 << 20;

pub struct EarlyMap {
    map: Arc<memmap2::MmapRaw>,
    file: std::fs::File,
    mapped: usize,
    /// The file's length, which only `finish` may cut: what was lent of it
    /// can hold data past what the helpers were told of.
    len: usize,
    stop: Arc<AtomicBool>,
    helpers: Vec<std::thread::JoinHandle<()>>,
    faulted: Arc<AtomicUsize>,
}

impl EarlyMap {
    /// Map `file`, a fresh empty output, or give it back when that fails.
    pub fn new(file: std::fs::File) -> Result<Self, std::fs::File> {
        let Ok(map) = memmap2::MmapOptions::new().len(SPAN).map_raw(&file) else {
            return Err(file);
        };
        // Faults then take the file's pages in large folios (see the crate).
        if bald_large_folio_output::large_folios(&file) {
            let _ = map.advise(memmap2::Advice::HugePage);
        }
        Ok(Self {
            map: Arc::new(map),
            file,
            mapped: 0,
            len: 0,
            stop: Arc::default(),
            helpers: Vec::new(),
            faulted: Arc::default(),
        })
    }

    /// The file is at least `lower` bytes: fault in the pages up to there on
    /// `helpers` threads.
    pub fn grow(&mut self, lower: usize, helpers: usize) -> std::io::Result<()> {
        let end = lower.min(SPAN) / CHUNK * CHUNK;
        if end <= self.mapped {
            return Ok(());
        }
        self.lengthen(end)?;
        let next = Arc::new(AtomicUsize::new(self.mapped));
        self.mapped = end;
        for _ in 0..helpers {
            let (map, next, stop, faulted) = (self.map.clone(), next.clone(), self.stop.clone(), self.faulted.clone());
            let helper = std::thread::Builder::new().spawn(move || {
                while !stop.load(Ordering::Relaxed) {
                    let from = next.fetch_add(CHUNK, Ordering::Relaxed);
                    // An older kernel, or a full file system, refuses: the
                    // writer then faults the pages itself.
                    if from >= end || map.advise_range(memmap2::Advice::PopulateWrite, from, CHUNK).is_err() {
                        return;
                    }
                    faulted.fetch_add(CHUNK, Ordering::Relaxed);
                }
            });
            self.helpers.extend(helper);
        }
        Ok(())
    }

    fn lengthen(&mut self, len: usize) -> std::io::Result<()> {
        if len > self.len {
            self.file.set_len(len as u64)?;
            self.len = len;
        }
        Ok(())
    }

    /// The file's first `len` bytes, for the caller to write while the
    /// helpers go on; `None` if they pass the mapping's end or may not be.
    pub fn start(&mut self, len: usize) -> std::io::Result<Option<&mut [u8]>> {
        if len > SPAN {
            return Ok(None);
        }
        // Past the process's limit, lengthening the file would end it.
        let limit = rustix::process::getrlimit(rustix::process::Resource::Fsize).current;
        if limit.is_some_and(|limit| limit < len as u64) {
            return Ok(None);
        }
        self.lengthen(len)?;
        // SAFETY: the file backs the mapping's first `len` bytes. The helpers
        // only ask the kernel for its pages, which leaves their bytes alone,
        // and this borrow of self is the only access to those.
        Ok(Some(unsafe { std::slice::from_raw_parts_mut(self.map.as_mut_ptr(), len) }))
    }

    /// The whole file, sized `size`, once the helpers have stopped; `None`
    /// if it is larger than the mapping.
    pub fn finish(&mut self, size: usize) -> std::io::Result<Option<&mut [u8]>> {
        self.stop_helpers();
        if size > SPAN {
            return Ok(None);
        }
        self.file.set_len(size as u64)?;
        // SAFETY: the file backs the mapping's first `size` bytes, the helpers
        // have been joined, and this borrow of self is the only access.
        Ok(Some(unsafe { std::slice::from_raw_parts_mut(self.map.as_mut_ptr(), size) }))
    }

    /// Bytes the helpers faulted in.
    pub fn faulted(&self) -> usize {
        self.faulted.load(Ordering::Relaxed)
    }

    /// Unmap everything and return the file, whatever length it now has.
    pub fn into_file(self) -> std::fs::File {
        self.file.try_clone().unwrap_or_else(|error| panic!("cannot duplicate an open output file: {error}"))
    }

    /// Stop and join the helpers; `finish` does so too.
    pub fn stop_helpers(&mut self) {
        self.stop.store(true, Ordering::Relaxed);
        for helper in self.helpers.drain(..) {
            let _ = helper.join();
        }
    }
}

impl Drop for EarlyMap {
    fn drop(&mut self) {
        self.stop_helpers();
    }
}

#[cfg(test)]
mod tests {
    use super::{CHUNK, EarlyMap};

    #[test]
    fn what_was_lent_survives_a_smaller_hint() {
        let output = tempfile::NamedTempFile::new().unwrap();
        let mut early = EarlyMap::new(output.reopen().unwrap()).unwrap();
        let size = 2 * CHUNK + 100;
        early.start(3 * CHUNK).unwrap().unwrap()[size - 1] = 7;
        early.grow(size, 1).unwrap();
        assert_eq!(early.start(size).unwrap().unwrap()[size - 1], 7);
        assert_eq!(early.finish(size).unwrap().unwrap()[size - 1], 7);
        drop(early);
        assert_eq!(std::fs::read(output.path()).unwrap()[size - 1], 7);
    }

    #[test]
    fn a_grown_file_ends_with_the_writers_bytes_at_any_final_size() {
        for size in [5, CHUNK - 1, 2 * CHUNK, 3 * CHUNK + 7] {
            let output = tempfile::NamedTempFile::new().unwrap();
            let mut early = EarlyMap::new(output.reopen().unwrap()).unwrap();
            early.grow(CHUNK + 1, 2).unwrap();
            early.grow(2 * CHUNK, 2).unwrap();
            let bytes = early.finish(size).unwrap().unwrap();
            assert!(bytes.iter().all(|&byte| byte == 0));
            bytes.iter_mut().zip(0u32..).for_each(|(byte, at)| *byte = (at % 251) as u8);
            assert!(early.faulted() <= 2 * CHUNK);
            drop(early);
            let written = std::fs::read(output.path()).unwrap();
            assert_eq!(written.len(), size);
            assert!(written.iter().zip(0u32..).all(|(&byte, at)| byte == (at % 251) as u8));
        }
    }
}
