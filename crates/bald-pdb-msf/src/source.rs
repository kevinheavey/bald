//! A PDB's large streams read with positional reads rather than through
//! its map. Pages read through a map join the process's working set, and
//! unmapping a 1 GiB PDB a patch read so cost tens of milliseconds, for
//! every page. The hashes of the pages read stand in for them when
//! `write_back` compares what it writes with the file.
use std::fs::File;
use std::sync::OnceLock;

pub(crate) struct Source<'a> {
    file: &'a File,
    /// Each page's hash, once a positional read has seen all of it.
    hashes: Box<[OnceLock<u128>]>,
}

impl<'a> Source<'a> {
    pub(crate) fn new(file: &'a File, pages: usize) -> Self {
        Self { file, hashes: (0..pages).map(|_| OnceLock::new()).collect() }
    }

    /// A handle for one thread's reads: Windows serializes reads through one
    /// file object, so each thread opens its own on the same file.
    pub(crate) fn handle(&self) -> Option<File> {
        reopen(self.file)
    }

    /// Fill `out` from `at`, through `handle` if given.
    pub(crate) fn read(&self, handle: Option<&File>, at: u64, out: &mut [u8]) -> std::io::Result<()> {
        read_exact_at(handle.unwrap_or(self.file), at, out)
    }

    /// Remember the hash of `page`, whose whole bytes `bytes` are.
    pub(crate) fn note(&self, page: usize, bytes: &[u8]) {
        if let Some(slot) = self.hashes.get(page) {
            let _ = slot.set(hash(bytes, bytes.len()));
        }
    }

    /// Whether `page` holds `chunk` and then zeros, to its `size` bytes, if
    /// its hash is known.
    pub(crate) fn same(&self, page: usize, chunk: &[u8], size: usize) -> Option<bool> {
        let known = self.hashes.get(page)?.get()?;
        Some(hash(chunk, size) == *known)
    }
}

/// The hash of `bytes` followed by zeros up to `size` bytes.
fn hash(bytes: &[u8], size: usize) -> u128 {
    if bytes.len() >= size {
        return twox_hash::XxHash3_128::oneshot_with_seed(0, bytes);
    }
    // A stream's last, partial page: at most one per stream.
    let mut page = vec![0; size];
    page[..bytes.len()].copy_from_slice(bytes);
    twox_hash::XxHash3_128::oneshot_with_seed(0, &page)
}

#[cfg(windows)]
fn reopen(file: &File) -> Option<File> {
    use std::os::windows::io::{AsRawHandle, FromRawHandle};
    #[link(name = "kernel32")]
    unsafe extern "system" {
        fn ReOpenFile(original: *mut std::ffi::c_void, access: u32, share: u32, flags: u32) -> *mut std::ffi::c_void;
    }
    const GENERIC_READ: u32 = 0x8000_0000;
    const SHARE_ALL: u32 = 0x7;
    // SAFETY: `file` is an open handle for the call's duration; a returned
    // handle is new, and owned by the `File` made of it.
    let handle = unsafe { ReOpenFile(file.as_raw_handle(), GENERIC_READ, SHARE_ALL, 0) };
    if handle.is_null() || handle as isize == -1 {
        return None;
    }
    // SAFETY: `handle` is a valid handle nothing else owns.
    Some(unsafe { File::from_raw_handle(handle) })
}

#[cfg(not(windows))]
fn reopen(_: &File) -> Option<File> {
    // Positional reads of one descriptor run in parallel.
    None
}

#[cfg(windows)]
fn read_exact_at(file: &File, mut at: u64, mut out: &mut [u8]) -> std::io::Result<()> {
    use std::os::windows::fs::FileExt;
    while !out.is_empty() {
        match file.seek_read(out, at)? {
            0 => return Err(std::io::ErrorKind::UnexpectedEof.into()),
            n => {
                out = &mut out[n..];
                at += n as u64;
            }
        }
    }
    Ok(())
}

#[cfg(unix)]
fn read_exact_at(file: &File, at: u64, out: &mut [u8]) -> std::io::Result<()> {
    std::os::unix::fs::FileExt::read_exact_at(file, out, at)
}
