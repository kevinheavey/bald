//! A binary object whose data bytes are the input file's own pages.

/// `value` rounded up to the page size.
pub(crate) fn page_align(value: u64) -> u64 {
    let page = page_size() as u64;
    value.div_ceil(page) * page
}

#[cfg(unix)]
fn page_size() -> usize {
    match bald_memory_advice::pages::page_size() {
        0 => 4096,
        size => size,
    }
}

#[cfg(not(unix))]
fn page_size() -> usize {
    4096
}

/// Headers in private anonymous pages, then a second view of the input's
/// shared, read-only file mapping: neither the reservation (PROT_NONE) nor
/// the file pages count against RLIMIT_DATA.
#[cfg(target_os = "linux")]
pub(crate) struct Mapping {
    region: bald_memory_advice::reservation::Reservation,
    len: usize,
}

#[cfg(target_os = "linux")]
impl Mapping {
    pub(crate) fn bytes(&self) -> &[u8] {
        let base = self.region.address().cast_const();
        // SAFETY: `new` mapped `len` readable bytes at `base`; they stay
        // mapped until drop and nothing writes them.
        unsafe { std::slice::from_raw_parts(base, self.len) }
    }

    /// `None` unless `data` starts a shared mapping (an mmapped input file),
    /// which `mremap` can map a second time.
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
        let mut region = bald_memory_advice::reservation::Reservation::inaccessible(reserved)?;
        let base = region.address().cast::<libc::c_void>();
        // SAFETY: both targets lie inside the reservation this owns. With an
        // old size of zero, mremap leaves `data` mapped and maps its pages
        // again; it refuses (EINVAL) anything but a shared mapping.
        let view = unsafe {
            libc::mremap(
                data.as_ptr() as *mut libc::c_void,
                0,
                data_pages,
                libc::MREMAP_MAYMOVE | libc::MREMAP_FIXED,
                base.byte_add(data_off),
            )
        };
        if view == libc::MAP_FAILED {
            region.disown_from(data_off);
            return None;
        }
        // SAFETY: as above.
        let headers = unsafe {
            libc::mmap(
                base,
                data_off,
                libc::PROT_READ | libc::PROT_WRITE,
                libc::MAP_PRIVATE | libc::MAP_ANONYMOUS | libc::MAP_FIXED,
                -1,
                0,
            )
        };
        if headers == libc::MAP_FAILED {
            region.disown_from(0);
            return None;
        }
        // SAFETY: the header pages were just mapped writable at `base`.
        unsafe {
            std::ptr::copy_nonoverlapping(head.as_ptr(), base.cast::<u8>(), head.len());
            libc::mprotect(base, data_off, libc::PROT_READ);
        }
        Some(Self { region, len })
    }
}
