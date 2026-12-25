//! Page discard for completed regions of a shared output file.
use std::marker::PhantomData;

/// Authority to discard pages of one output mapping while its bytes are
/// split among writers. Never infer this from the address of a byte slice:
/// MADV_DONTNEED could silently zero heap or private mapping contents.
#[derive(Clone, Copy)]
pub struct FilePages<'map> {
    #[cfg(target_os = "linux")]
    base: std::num::NonZeroUsize,
    #[cfg(target_os = "linux")]
    len: usize,
    live: PhantomData<&'map ()>,
}

impl<'map> FilePages<'map> {
    /// Keep the mapping borrowed until its writers and discard tasks finish.
    ///
    /// # Safety
    /// The bytes must be backed by a writable shared file mapping which
    /// preserves every byte on refault. No external changes to the file are
    /// allowed for the lifetime of this borrow.
    #[inline]
    pub unsafe fn bind(bytes: &'map mut [u8]) -> (&'map mut [u8], Self) {
        let pages = Self {
            #[cfg(target_os = "linux")]
            base: std::num::NonZeroUsize::new(bytes.as_ptr() as usize).unwrap(),
            #[cfg(target_os = "linux")]
            len: bytes.len(),
            live: PhantomData,
        };
        (bytes, pages)
    }

    /// For an output in private memory, no page of which may be discarded.
    #[inline]
    pub fn none(bytes: &'map mut [u8]) -> (&'map mut [u8], Self) {
        let pages = Self {
            #[cfg(target_os = "linux")]
            base: std::num::NonZeroUsize::MIN,
            #[cfg(target_os = "linux")]
            len: 0,
            live: PhantomData,
        };
        (bytes, pages)
    }

    /// Discard the translations for a finished part of the file.
    #[inline]
    pub fn discard(self, bytes: &[u8]) {
        #[cfg(target_os = "linux")]
        if self.contains(bytes.as_ptr() as usize, bytes.len()) {
            // SAFETY: the range is within the retained shared mapping.
            // Linux refuses unaligned starts and preserves the dirty bytes
            // in the file's page cache, including on a partial final page.
            unsafe { libc::madvise(bytes.as_ptr().cast_mut().cast(), bytes.len(), libc::MADV_DONTNEED) };
        }
        #[cfg(not(target_os = "linux"))]
        let _ = bytes;
    }

    #[cfg(target_os = "linux")]
    #[inline]
    fn contains(self, address: usize, len: usize) -> bool {
        len != 0 && len <= self.len && address.wrapping_sub(self.base.get()) <= self.len - len
    }
}

#[cfg(all(test, target_os = "linux"))]
mod tests {
    use super::FilePages;
    use memmap2::MmapMut;

    #[test]
    fn discard_is_confined_to_the_borrowed_file() {
        let file = tempfile::tempfile().unwrap();
        let size = 128 << 10;
        file.set_len(size as u64).unwrap();
        // SAFETY: this anonymous file and its shared mapping have no other users.
        let mut map = unsafe { MmapMut::map_mut(&file) }.unwrap();
        // SAFETY: the exclusively held file cannot change during the borrow.
        let (data, pages) = unsafe { FilePages::bind(&mut map) };
        let base = data.as_ptr() as usize;
        assert!(pages.contains(base, size));
        assert!(pages.contains(base + size - 1, 1));
        assert!(!pages.contains(base - 1, 1));
        assert!(!pages.contains(base + size, 1));
        assert!(!pages.contains(base + 1, size));
        assert!(!pages.contains(base, 0));
        assert!(!pages.contains(base, usize::MAX));
        assert!(!pages.contains(usize::MAX, 2));
        let mut private = MmapMut::map_anon(size).unwrap();
        private.fill(0x5d);
        pages.discard(&private);
        assert!(private.iter().all(|&byte| byte == 0x5d));
        let (data, pages) = FilePages::none(&mut private);
        pages.discard(data);
        assert!(data.iter().all(|&byte| byte == 0x5d));
    }
}
