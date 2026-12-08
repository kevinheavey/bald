//! A binary object whose data bytes are the input file's own pages.

/// `value` rounded up to the page size.
pub(crate) fn page_align(value: u64) -> u64 {
    let page = page_size() as u64;
    value.div_ceil(page) * page
}

#[cfg(unix)]
fn page_size() -> usize {
    // SAFETY: sysconf reads a constant of the running system.
    usize::try_from(unsafe { libc::sysconf(libc::_SC_PAGESIZE) }).unwrap_or(4096).max(1)
}

#[cfg(not(unix))]
fn page_size() -> usize {
    4096
}

/// Headers in private anonymous pages, then a second view of the input's
/// shared, read-only file mapping: neither the reservation (PROT_NONE) nor
/// the file pages count against RLIMIT_DATA.
pub(crate) struct Mapping {
    base: usize,
    reserved: usize,
    len: usize,
}

impl Mapping {
    pub(crate) fn bytes(&self) -> &[u8] {
        // SAFETY: `new` mapped `len` readable bytes at `base`; they stay
        // mapped until drop and nothing writes them.
        unsafe { std::slice::from_raw_parts(self.base as *const u8, self.len) }
    }

    /// `None` unless `data` starts a shared mapping (an mmapped input file),
    /// which `mremap` can map a second time.
    #[cfg(target_os = "linux")]
    pub(crate) fn new(head: &[u8], data_off: usize, data: &[u8]) -> Option<Self> {
        let page = page_size();
        if data.is_empty()
            || head.len() > data_off
            || !data_off.is_multiple_of(page)
            || !(data.as_ptr() as usize).is_multiple_of(page)
        {
            return None;
        }
        let len = data_off.checked_add(data.len())?;
        let reserved = usize::try_from(page_align(len as u64)).ok()?;
        let data_pages = reserved - data_off;
        // SAFETY: a fresh inaccessible reservation; the fixed mappings below
        // replace parts of it and nothing else.
        let base = unsafe {
            libc::mmap(
                std::ptr::null_mut(),
                reserved,
                libc::PROT_NONE,
                libc::MAP_PRIVATE | libc::MAP_ANONYMOUS | libc::MAP_NORESERVE,
                -1,
                0,
            )
        };
        if base == libc::MAP_FAILED {
            return None;
        }
        let mapping = Self { base: base as usize, reserved, len };
        // SAFETY: both targets lie inside the reservation this owns. With an
        // old size of zero, mremap leaves `data` mapped and maps its pages
        // again; it refuses (EINVAL) anything but a shared mapping.
        let mapped = unsafe {
            let view = libc::mremap(
                data.as_ptr() as *mut libc::c_void,
                0,
                data_pages,
                libc::MREMAP_MAYMOVE | libc::MREMAP_FIXED,
                (mapping.base + data_off) as *mut libc::c_void,
            );
            let headers = libc::mmap(
                base,
                data_off,
                libc::PROT_READ | libc::PROT_WRITE,
                libc::MAP_PRIVATE | libc::MAP_ANONYMOUS | libc::MAP_FIXED,
                -1,
                0,
            );
            view != libc::MAP_FAILED && headers != libc::MAP_FAILED
        };
        if !mapped {
            return None;
        }
        // SAFETY: the header pages were just mapped writable at `base`.
        unsafe {
            std::ptr::copy_nonoverlapping(head.as_ptr(), base.cast::<u8>(), head.len());
            libc::mprotect(base, data_off, libc::PROT_READ);
        }
        Some(mapping)
    }

    #[cfg(not(target_os = "linux"))]
    pub(crate) fn new(_: &[u8], _: usize, _: &[u8]) -> Option<Self> {
        None
    }
}

impl Drop for Mapping {
    fn drop(&mut self) {
        #[cfg(unix)]
        // SAFETY: the reservation is this value's own and no borrow outlives it.
        unsafe {
            libc::munmap(self.base as *mut libc::c_void, self.reserved);
        }
        #[cfg(not(unix))]
        let _ = (self.base, self.reserved);
    }
}
