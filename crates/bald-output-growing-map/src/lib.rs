//! Linux: map a growing output file once, and fault its pages in on helper
//! threads as a lower bound on its size rises.
//!
//! A mapping may reach past the end of its file, so one of [`SPAN`] serves
//! every size: growing only sets the file's length. The helpers populate
//! pages with `MADV_POPULATE_WRITE`, which never changes their bytes.
#![cfg(target_os = "linux")]

use std::sync::Arc;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};

/// The largest PDB is 16 GiB (`bald_pdb_msf_write`).
const SPAN: usize = 16 << 30;
/// Populated at a time: what stopping may have to wait for.
const CHUNK: usize = 8 << 20;

/// A part of the file, for its holder alone to write.
pub struct Lent {
    map: Arc<memmap2::MmapRaw>,
    start: usize,
    len: usize,
}

// SAFETY: a mapping's address is the same on every thread, and only the
// holder of a `Lent` reaches its bytes.
unsafe impl Send for Lent {}
// SAFETY: as above; sharing one only reads.
unsafe impl Sync for Lent {}

impl std::ops::Deref for Lent {
    type Target = [u8];
    fn deref(&self) -> &[u8] {
        // SAFETY: `lend` gave the file these bytes and keeps them, and lends
        // each to one holder.
        unsafe { std::slice::from_raw_parts(self.map.as_ptr().add(self.start), self.len) }
    }
}

impl std::ops::DerefMut for Lent {
    fn deref_mut(&mut self) -> &mut [u8] {
        // SAFETY: as in `deref`; the borrow of self is the only access.
        unsafe { std::slice::from_raw_parts_mut(self.map.as_mut_ptr().add(self.start), self.len) }
    }
}

pub struct EarlyMap {
    map: Arc<memmap2::MmapRaw>,
    file: std::fs::File,
    mapped: usize,
    /// The file's length, which only `finish` may cut: what was lent of it
    /// can hold data past what the helpers were told of.
    len: usize,
    /// Where the last `Lent` ends: a later one starts no earlier.
    lent: usize,
    stop: Arc<AtomicBool>,
    helpers: Vec<std::thread::JoinHandle<()>>,
    faulted: Arc<AtomicUsize>,
}

impl EarlyMap {
    /// Map `file`, a fresh empty output, or give it back when that fails.
    pub fn new(file: std::fs::File) -> Result<Self, std::fs::File> {
        // A device could map without being a file to size (`/dev/zero`).
        if !file.metadata().is_ok_and(|metadata| metadata.is_file()) {
            return Err(file);
        }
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
            lent: 0,
            stop: Arc::default(),
            helpers: Vec::new(),
            faulted: Arc::default(),
        })
    }

    pub fn file(&self) -> &std::fs::File {
        &self.file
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

    /// Give the file `range`, which starts no earlier than the last one
    /// ended, and hand it out; `None` past the mapping's end. The helpers go
    /// on: they change no bytes.
    pub fn lend(&mut self, range: std::ops::Range<usize>) -> std::io::Result<Option<Lent>> {
        assert!(self.lent <= range.start && range.start <= range.end, "these bytes are lent already");
        if range.end > SPAN {
            return Ok(None);
        }
        self.lengthen(range.end)?;
        self.lent = range.end;
        Ok(Some(Lent { map: self.map.clone(), start: range.start, len: range.len() }))
    }

    /// Size the file `size`, which holds all that was lent, once the helpers
    /// have stopped.
    pub fn seal(&mut self, size: usize) -> std::io::Result<()> {
        assert!(self.lent <= size, "the file still holds lent bytes");
        self.stop_helpers();
        self.file.set_len(size as u64)?;
        self.len = size;
        Ok(())
    }

    /// The whole file, sized `size`, once the helpers have stopped; `None`
    /// if it is larger than the mapping.
    pub fn finish(&mut self, size: usize) -> std::io::Result<Option<&mut [u8]>> {
        assert_eq!(self.lent, 0, "the file still holds lent bytes");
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
    fn lent_parts_hold_what_their_holders_write_while_pages_come() {
        let output = tempfile::NamedTempFile::new().unwrap();
        let mut early = EarlyMap::new(output.reopen().unwrap()).unwrap();
        early.grow(4 * CHUNK, 2).unwrap();
        let mut head = early.lend(0..CHUNK + 5).unwrap().unwrap();
        let mut tail = early.lend(CHUNK + 5..5 * CHUNK).unwrap().unwrap();
        assert!(early.lend(super::SPAN..super::SPAN + 1).unwrap().is_none());
        std::thread::scope(|scope| {
            scope.spawn(|| head.fill(1));
            tail.fill(2);
        });
        early.seal(5 * CHUNK + 3).unwrap();
        drop((head, tail, early));
        let written = std::fs::read(output.path()).unwrap();
        assert!(written[..CHUNK + 5].iter().all(|&byte| byte == 1));
        assert!(written[CHUNK + 5..5 * CHUNK].iter().all(|&byte| byte == 2));
        assert_eq!(written[5 * CHUNK..], [0; 3]);
    }

    #[test]
    #[should_panic(expected = "lent already")]
    fn no_byte_is_lent_twice() {
        let mut early = EarlyMap::new(tempfile::tempfile().unwrap()).unwrap();
        let _first = early.lend(0..9).unwrap();
        let _ = early.lend(8..10);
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
