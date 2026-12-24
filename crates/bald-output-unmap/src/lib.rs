//! Background teardown of a completed writable output mapping.
//!
//! Unmapping a multi-GiB output marks every written page dirty again under
//! the file's page-cache lock, one page at a time. When the link still has
//! parallel work after the write (building `.gdb_index` from the image),
//! that serial teardown can run beside it instead of before it.

pub mod pages;
use memmap2::{Mmap, MmapMut};
use pages::FilePages;
use rayon::prelude::*;
use std::ops::Range;

/// The completed ELF held for a raw output conversion. The file may
/// have been prepared with more space than the image actually uses.
pub struct FinishedImage {
    pub file: std::fs::File,
    pub map: MmapMut,
    pub len: usize,
}

impl FinishedImage {
    pub fn bytes_mut(&mut self) -> &mut [u8] {
        &mut self.map[..self.len]
    }

    /// Keep a prefix already packed into the mapping. A file cannot
    /// be resized with a live mapping on Windows.
    pub fn truncate(self, len: usize) -> std::io::Result<()> {
        drop(self.map);
        self.file.set_len(len as u64)
    }

    /// Overwrite the populated file pages before trimming the ELF tail.
    pub fn replace(self, bytes: &[u8]) -> std::io::Result<()> {
        self.replace_with(bytes, |_| false)
    }

    /// Drop the ELF mapping before trying a mapped replacement. A declined
    /// or partial write is retried in full from the beginning of the file.
    pub fn replace_with(self, bytes: &[u8], mapped: impl FnOnce(&std::fs::File) -> bool) -> std::io::Result<()> {
        self.replace_parts(&[bytes], mapped)
    }

    /// Empty the file and make it `len` zeros, which take no space where the
    /// file system has holes, for a caller that writes the few other bytes.
    pub fn into_zeros(self, len: u64) -> std::io::Result<std::fs::File> {
        drop(self.map);
        self.file.set_len(0)?;
        self.file.set_len(len)?;
        Ok(self.file)
    }

    /// As [`Self::replace_with`] for an ordered sequence of disjoint batches.
    pub fn replace_parts(
        mut self,
        parts: &[&[u8]],
        mapped: impl FnOnce(&std::fs::File) -> bool,
    ) -> std::io::Result<()> {
        use std::io::{Seek, Write};
        drop(self.map);
        let len = parts
            .iter()
            .try_fold(0u64, |sum, bytes| sum.checked_add(bytes.len() as u64))
            .ok_or_else(|| std::io::Error::other("output size overflow"))?;
        if !mapped(&self.file) {
            self.file.rewind()?;
            for part in parts {
                self.file.write_all(part)?;
            }
        }
        self.file.set_len(len)
    }
}

/// A completed output mapping being discarded on another thread. The mapping
/// holds the file's write count, so the owner must be joined (or dropped,
/// which joins) before the output is reported complete: a build that then
/// executes the output would otherwise see ETXTBSY.
pub struct PendingUnmap(Option<Running>);

enum Running {
    /// An unmap, done already where no thread could be made.
    Unmap(bald_execution::threads::Join<'static, ()>),
    Thread(std::thread::JoinHandle<()>),
}

impl PendingUnmap {
    /// Wait until the mapping is gone.
    pub fn join(mut self) {
        self.wait();
    }

    fn wait(&mut self) {
        // The thread only issues advice and unmaps; a panic there leaves
        // nothing to recover, and the mapping is gone either way.
        let _ = match self.0.take() {
            Some(Running::Unmap(unmap)) => unmap.join(),
            Some(Running::Thread(thread)) => thread.join(),
            None => Ok(()),
        };
    }
}

impl Drop for PendingUnmap {
    fn drop(&mut self) {
        self.wait();
    }
}

#[cfg_attr(not(target_os = "linux"), expect(unused_variables, reason = "only Linux discards ahead of the unmap"))]
fn discard_owned(map: &MmapMut, start: usize, len: usize) {
    // SAFETY: both teardown paths own the whole mapping exclusively, with
    // no live byte views. The disjoint chunks are within its length.
    #[cfg(target_os = "linux")]
    let _ = unsafe { map.unchecked_advise_range(memmap2::UncheckedAdvice::DontNeed, start, len) };
}

#[cfg_attr(not(target_os = "linux"), expect(unused_variables, reason = "only Linux discards ahead of the unmap"))]
fn discard_read_only(map: &Mmap, start: usize, len: usize) {
    // SAFETY: the background teardown owns the whole mapping, of a shared
    // file, with no live byte views; the chunks are within its length.
    #[cfg(target_os = "linux")]
    let _ = unsafe { map.unchecked_advise_range(memmap2::UncheckedAdvice::DontNeed, start, len) };
}

/// Drop `map` on a new thread. Its translations are discarded in bounded
/// chunks first: each chunk holds the process's mmap lock only for reading,
/// so another thread can map the finished file between chunks.
pub fn discard_in_background(map: MmapMut) -> PendingUnmap {
    unmap_in_background(map, |map| map.len(), discard_owned)
}

/// As [`discard_in_background`], for a mapping the finished output was read
/// through. Left to exit, it would hold the output open: a relink right after
/// could not take its lease, and would link in full instead of patching.
pub fn unmap_read_only_in_background(map: Mmap) -> PendingUnmap {
    unmap_in_background(map, |map| map.len(), discard_read_only)
}

fn unmap_in_background<T: Send + 'static>(map: T, len: fn(&T) -> usize, discard: fn(&T, usize, usize)) -> PendingUnmap {
    if bald_execution::embedded() {
        drop(map);
        return PendingUnmap(None);
    }
    let unmap = bald_execution::threads::spawn(move || {
        const CHUNK: usize = 64 << 20;
        let len = len(&map);
        for offset in (0..len).step_by(CHUNK) {
            discard(&map, offset, CHUNK.min(len - offset));
        }
        drop(map);
    });
    PendingUnmap(Some(Running::Unmap(unmap)))
}

static DEFERRED: bald_par::Mutex<Vec<PendingUnmap>> = bald_par::Mutex::new(Vec::new());

/// Keep `pending` running until [`join_deferred`]. Only for a process whose
/// exit reports completion: until then the mapping holds the output's
/// write count.
pub fn defer_until_exit(pending: PendingUnmap) {
    DEFERRED.with(|deferred| deferred.push(pending));
}

/// Keep a teardown thread running until [`join_deferred`], as
/// [`defer_until_exit`] does an unmap.
pub fn defer_thread_until_exit(thread: std::thread::JoinHandle<()>) {
    defer_until_exit(PendingUnmap(Some(Running::Thread(thread))));
}

/// Join `pending` now, or with [`defer`] leave it for [`join_deferred`].
pub fn settle(pending: Option<PendingUnmap>, defer: bool) {
    match pending {
        Some(pending) if defer => defer_until_exit(pending),
        Some(pending) => pending.join(),
        None => {}
    }
}

pub fn join_deferred() {
    let pending = DEFERRED.with(std::mem::take);
    drop(pending);
}

type Work = Box<dyn FnOnce() + Send>;

static AFTER_RELEASE: bald_par::Mutex<Vec<Work>> = bald_par::Mutex::new(Vec::new());

/// Do `work` in an early-exit worker once it has released the build
/// ([`run_after_release`]): what the outputs want done that the build need
/// not wait for. A link that releases no build never does it.
pub fn after_release(work: impl FnOnce() + Send + 'static) {
    AFTER_RELEASE.with(|after| after.push(Box::new(work)));
}

/// Write `view`'s dirty pages back in order once the build is released
/// ([`after_release`]). A new file's valid data length stays where it was
/// until Windows writes a mapped view's pages back, which it does late and
/// in no order, zero-filling on disk up to each page while it holds the
/// file's paging lock: any close of the file meanwhile, a relink's
/// included, waits, for hundreds of milliseconds. Written back in order,
/// nothing is zero-filled. `view` must stay mapped until the process
/// exits, as a committed output transaction leaves it.
///
/// A flush holds the file's lock while it writes, and the next link of the
/// output opens the file: flushed whole, a 1 GiB PDB kept a relink started
/// right after waiting for most of a second. Flushed a chunk at a time,
/// still in order, an open waits for one chunk at most.
pub fn flush_after_release(view: &[u8]) {
    #[cfg(windows)]
    {
        const CHUNK: usize = 16 << 20;
        let (at, len) = (view.as_ptr() as usize, view.len());
        after_release(move || {
            #[link(name = "kernel32")]
            unsafe extern "system" {
                fn FlushViewOfFile(base: *const std::ffi::c_void, len: usize) -> i32;
            }
            for start in (0..len).step_by(CHUNK) {
                // SAFETY: the view is still mapped (see above); flushing
                // reads no memory, and a failure leaves the pages to Windows.
                unsafe { FlushViewOfFile((at + start) as *const std::ffi::c_void, CHUNK.min(len - start)) };
            }
        });
    }
    #[cfg(not(windows))]
    let _ = view;
}

/// Do the work [`after_release`] registered if `released`, the build having
/// been released and the link committed; else drop it undone.
pub fn run_after_release(released: bool) {
    let work = AFTER_RELEASE.with(std::mem::take);
    if released {
        work.into_iter().for_each(|work| work());
    }
}

static OPEN_UNTIL_EXIT: bald_par::Mutex<Vec<std::fs::File>> = bald_par::Mutex::new(Vec::new());

/// Keep `file` open until the process exits, which closes it. Only for a
/// one-shot process whose fork parent is released before that exit.
pub fn close_at_exit(file: std::fs::File) {
    OPEN_UNTIL_EXIT.with(|open| open.push(file));
}

/// Drop a finished output mapping's page translations before unmapping it.
/// Discarding bounded chunks from two threads measured faster than one
/// unmap of the whole range (godot: 18 -> 10 ms); more threads contend on
/// the file's dirty-page lock that every written page takes here.
pub fn discard_pages(par: &bald_par::Par, map: &mut MmapMut, range: Range<usize>) {
    #[cfg(target_os = "linux")]
    {
        const CHUNK: usize = 16 << 20;
        const WORKERS: usize = 2;
        // A multiple of every page size Linux uses.
        const ALIGN: usize = 64 << 10;
        assert!(range.end <= map.len());
        let len = range.len();
        // A mapping under two chunks is halved, so both workers get a part:
        // a Firedancer test's 11 MB output took one worker the whole range.
        let chunk = CHUNK.min(len.div_ceil(WORKERS).next_multiple_of(ALIGN)).max(ALIGN);
        let chunks = len.div_ceil(chunk);
        let next = std::sync::atomic::AtomicUsize::new(0);
        let discard = || {
            loop {
                let index = next.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                if index >= chunks {
                    break;
                }
                let start = index * chunk;
                discard_owned(map, range.start + start, chunk.min(len - start));
            }
        };
        // A pool worker needs no new stack: spawning a thread maps one,
        // which waits for the first chunk's advice to release the mmap lock.
        if WORKERS.min(chunks) > 1 {
            par.join(|_| discard(), |_| discard());
        } else {
            discard();
        }
    }
    #[cfg(not(target_os = "linux"))]
    let _ = (par, map, range);
}

/// Drop a fresh output's translations before unmapping it, when the policy
/// expects that to beat unmapping it. Every written page takes the file's
/// dirty-page lock here, so more than two workers only contend on it (as for
/// [`discard_pages`]).
pub fn discard_fresh_pages(par: &bald_par::Par, map: &mut MmapMut, len: usize, streaming_write: bool) -> bool {
    #[cfg(target_os = "linux")]
    if bald_output_policy::output::PRODUCTION.parallel_page_discard(len, rayon::current_num_threads(), streaming_write)
    {
        discard_pages(par, map, 0..len);
        return true;
    }
    #[cfg(not(target_os = "linux"))]
    let _ = (par, map, len, streaming_write);
    false
}

/// Digest a finished mapped prefix, optionally dropping its translations in
/// the same tasks. The file's page-cache bytes remain available to readers.
pub fn digest_mapped_prefix(
    par: &bald_par::Par,
    data: &[u8],
    count: usize,
    discard: Option<FilePages<'_>>,
    zero: &[usize],
) -> Vec<bald_output_digest::DigestPartial> {
    // A chunk of `zero` (ascending) is a hole no writer filled: hash zeros
    // rather than fault its pages in.
    let partial = |index: usize, bytes: &[u8]| {
        if zero.binary_search(&index).is_ok() {
            debug_assert!(bytes.iter().all(|&byte| byte == 0));
            bald_output_digest::digest_zero_chunk(index)
        } else {
            bald_output_digest::digest_chunk_partial(index, bytes)
        }
    };
    let Some(pages) = discard else {
        let chunk = bald_output_digest::DIGEST_CHUNK;
        return par
            .chunks(&data[..(count * chunk).min(data.len())], chunk)
            .enumerate()
            .map(|(index, bytes)| partial(index, bytes))
            .collect();
    };
    #[cfg(target_os = "linux")]
    {
        const GROUP: usize = 16;
        let chunk = bald_output_digest::DIGEST_CHUNK;
        assert!(count <= data.len() / chunk);
        let batches: Vec<Vec<_>> = par
            .chunks(&data[..count * chunk], GROUP * chunk)
            .enumerate()
            .map(|(batch, bytes)| {
                let partials = bytes
                    .chunks(chunk)
                    .enumerate()
                    .map(|(index, bytes)| partial(batch * GROUP + index, bytes))
                    .collect();
                pages.discard(bytes);
                partials
            })
            .collect();
        batches.into_iter().flatten().collect()
    }
    #[cfg(not(target_os = "linux"))]
    {
        let _ = pages;
        bald_output_digest::digest_partials(par, data, 0, count)
    }
}

#[cfg(test)]
mod tests {
    use super::discard_in_background;

    fn mapped_pattern<const MODULUS: usize>(
        prefix: &str,
        size: u64,
    ) -> (std::path::PathBuf, std::fs::File, memmap2::MmapMut) {
        const { assert!(MODULUS > 0) };
        let dir = std::env::temp_dir().join(format!("{prefix}-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let file = std::fs::OpenOptions::new()
            .read(true)
            .write(true)
            .create(true)
            .truncate(true)
            .open(dir.join("out"))
            .unwrap();
        file.set_len(size).unwrap();
        let mut map = unsafe { memmap2::MmapMut::map_mut(&file).unwrap() };
        for (index, byte) in map.iter_mut().enumerate() {
            *byte = (index % MODULUS) as u8;
        }
        (dir, file, map)
    }

    #[test]
    fn a_partial_replacement_restarts_at_zero_and_trims_the_elf() {
        use std::io::Write;
        let (dir, file, map) = mapped_pattern::<13>("bald-partial-replacement", 1024);
        let image = super::FinishedImage { file, map, len: 1024 };
        let rewritten = |mut file: &std::fs::File| {
            file.write_all(b"partial write").unwrap();
            false
        };
        image.replace_parts(&[b"rec", b"", b"overed"], rewritten).unwrap();
        assert_eq!(std::fs::read(dir.join("out")).unwrap(), b"recovered");
        std::fs::remove_dir_all(dir).unwrap();
    }

    #[test]
    fn written_bytes_survive_background_discard() {
        let (dir, _file, map) = mapped_pattern::<251>("bald-unmap", 3 << 20);
        let path = dir.join("out");
        discard_in_background(map).join();
        let bytes = std::fs::read(&path).unwrap();
        assert!(bytes.iter().enumerate().all(|(i, &b)| b == (i % 251) as u8));
        std::fs::remove_dir_all(&dir).unwrap();
    }

    #[test]
    fn written_bytes_survive_chunked_discard() {
        let (dir, _file, mut map) = mapped_pattern::<239>("bald-discard", 40 << 20);
        let path = dir.join("out");
        bald_test_support_par::par(|par| super::discard_pages(par, &mut map, 0..40 << 20));
        assert!(map.iter().enumerate().all(|(i, &b)| b == (i % 239) as u8));
        drop(map);
        let bytes = std::fs::read(&path).unwrap();
        assert!(bytes.iter().enumerate().all(|(i, &b)| b == (i % 239) as u8));
        std::fs::remove_dir_all(&dir).unwrap();
    }
}

#[cfg(all(test, target_os = "linux"))]
mod digest_discard_tests {
    #[test]
    fn hole_chunks_digest_as_the_zeros_they_read() {
        let chunk = bald_output_digest::DIGEST_CHUNK;
        let file = tempfile::NamedTempFile::new().unwrap();
        file.as_file().set_len(6 * chunk as u64).unwrap();
        // SAFETY: the private test owns this sized file and its only mapping.
        let mut map = unsafe { memmap2::MmapMut::map_mut(file.as_file()) }.unwrap();
        map[..chunk + 5].fill(7);
        map[5 * chunk - 3..].fill(9);
        let reference = bald_test_support_par::par(|par| bald_output_digest::digest_partials(par, &map, 0, 6));
        let zero = bald_output_digest::whole_chunks(&[(chunk as u64 + 5, 5 * chunk as u64 - 3)], 6);
        assert_eq!(zero, [2, 3]);
        for discard in [false, true] {
            // SAFETY: the test owns this shared file and its only mapping.
            let (data, pages) = unsafe { super::FilePages::bind(&mut map) };
            let seen = bald_test_support_par::par(|par| {
                super::digest_mapped_prefix(par, data, 6, discard.then_some(pages), &zero)
            });
            assert_eq!(seen, reference);
        }
        assert_eq!(bald_output_digest::whole_chunks(&[(0, 9 * chunk as u64)], 6), [0, 1, 2, 3, 4, 5]);
    }

    #[test]
    fn shared_bytes_tail_and_later_header_patch_survive_discard() {
        let prefix = 17;
        let len = prefix * bald_output_digest::DIGEST_CHUNK + 257;
        let file = tempfile::NamedTempFile::new().unwrap();
        file.as_file().set_len(len as u64).unwrap();
        // SAFETY: the private test owns this sized file and its only mapping.
        let mut map = unsafe { memmap2::MmapMut::map_mut(file.as_file()) }.unwrap();
        let mut expected: Vec<u8> = (0..len).map(|i| (i ^ (i >> 13)) as u8).collect();
        map.copy_from_slice(&expected);
        let reference =
            bald_test_support_par::par(|par| bald_output_digest::digest_partials(par, &expected, 0, prefix));
        for workers in [1, 8] {
            let pool = rayon::ThreadPoolBuilder::new().num_threads(workers).build().unwrap();
            // SAFETY: the test owns this shared file and its only mapping.
            let (data, pages) = unsafe { super::FilePages::bind(&mut map) };
            let seen = bald_test_support_par::install(&pool, |par| {
                super::digest_mapped_prefix(par, data, prefix, Some(pages), &[])
            });
            assert_eq!(seen, reference);
            assert_eq!(&*map, expected);
        }
        // The content-hash build ID is patched after prefix advice in a link.
        map[17..37].fill(0x73);
        expected[17..37].fill(0x73);
        bald_test_support_par::par(|par| {
            super::discard_pages(par, &mut map, prefix * bald_output_digest::DIGEST_CHUNK..len)
        });
        drop(map);
        assert_eq!(std::fs::read(file.path()).unwrap(), expected);
    }
}
