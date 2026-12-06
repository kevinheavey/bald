//! A large `.strtab` assembled in private memory and written with `pwrite`.
//!
//! Names written through the output mapping dirty its page-cache pages one
//! mapped page at a time; unmapping them then marks each dirty under the
//! file's page-cache lock, which every writer contends on. A private
//! huge-page buffer takes the names instead, and one thread writes it to
//! the file, outside the workers' critical path, while the rest of the
//! image is written.
use std::sync::Mutex;
use std::thread::JoinHandle;

/// The output's string table, assembled away from its mapping.
pub struct StrtabFile {
    buffer: *mut u8,
    len: usize,
    offset: u64,
    file: std::fs::File,
    writer: Mutex<Option<JoinHandle<std::io::Result<()>>>>,
}

// SAFETY: the buffer is written by disjoint symbol units, then only read by
// the digest and the writer thread; `finish` joins the writer before drop.
unsafe impl Send for StrtabFile {}
// SAFETY: as above.
unsafe impl Sync for StrtabFile {}

impl StrtabFile {
    /// A buffer for `len` bytes destined for `offset` in `file`, if private
    /// memory can be mapped for it.
    pub fn new(file: &std::fs::File, offset: u64, len: usize) -> Option<Self> {
        let file = file.try_clone().ok()?;
        #[cfg(target_os = "linux")]
        {
            // SAFETY: a fresh private anonymous mapping; advice only changes backing.
            let buffer = unsafe {
                let address = libc::mmap(
                    std::ptr::null_mut(),
                    len.max(1),
                    libc::PROT_READ | libc::PROT_WRITE,
                    libc::MAP_PRIVATE | libc::MAP_ANONYMOUS,
                    -1,
                    0,
                );
                if address == libc::MAP_FAILED {
                    return None;
                }
                libc::madvise(address, len.max(1), libc::MADV_HUGEPAGE);
                address.cast::<u8>()
            };
            Some(Self { buffer, len, offset, file, writer: Mutex::new(None) })
        }
        #[cfg(not(target_os = "linux"))]
        {
            let _ = (file, offset, len);
            None
        }
    }

    /// The buffer the symbol units write names into.
    ///
    /// # Safety
    /// Only the string-table writer may use it, before [`Self::write_out`].
    #[allow(clippy::mut_from_ref)]
    pub(crate) unsafe fn bytes_mut(&self) -> &mut [u8] {
        // SAFETY: an owned mapping of `len` bytes; the caller's contract
        // gives the writer exclusive use.
        unsafe { std::slice::from_raw_parts_mut(self.buffer, self.len) }
    }

    pub(crate) fn bytes(&self) -> &[u8] {
        // SAFETY: an owned mapping of `len` bytes, no longer written.
        unsafe { std::slice::from_raw_parts(self.buffer, self.len) }
    }

    /// The table's file range.
    pub(crate) fn range(&self) -> std::ops::Range<usize> {
        self.offset as usize..self.offset as usize + self.len
    }

    /// Start writing the assembled table to the file.
    pub(crate) fn write_out(&self) {
        let (address, len, offset) = (self.buffer as usize, self.len, self.offset);
        let file = match self.file.try_clone() {
            Ok(file) => file,
            Err(error) => {
                *self.writer.lock().unwrap_or_else(|e| e.into_inner()) = Some(std::thread::spawn(move || Err(error)));
                return;
            }
        };
        let handle = std::thread::spawn(move || {
            use std::os::unix::fs::FileExt;
            // SAFETY: the mapping outlives this thread (`finish` joins it
            // before the owner drops) and nothing writes it any more.
            let bytes = unsafe { std::slice::from_raw_parts(address as *const u8, len) };
            file.write_all_at(bytes, offset)
        });
        *self.writer.lock().unwrap_or_else(|e| e.into_inner()) = Some(handle);
    }

    /// Wait until the table is in the file.
    pub fn finish(&self) -> std::io::Result<()> {
        let handle = self.writer.lock().unwrap_or_else(|e| e.into_inner()).take();
        match handle.map(JoinHandle::join) {
            Some(Ok(result)) => result,
            Some(Err(_)) => Err(std::io::Error::other("string table writer panicked")),
            None => Ok(()),
        }
    }
}

impl Drop for StrtabFile {
    fn drop(&mut self) {
        let _ = self.finish();
        #[cfg(target_os = "linux")]
        // SAFETY: the mapping made in `new`; the writer has joined.
        unsafe {
            libc::munmap(self.buffer.cast(), self.len.max(1));
        }
    }
}
