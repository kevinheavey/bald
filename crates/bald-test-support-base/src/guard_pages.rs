//! Writable test buffers with an inaccessible page at each end.
use memmap2::{MmapMut, MmapRaw};
use nix::sys::mman::{ProtFlags, mprotect};
use std::ptr::NonNull;

pub struct GuardedPages {
    map: MmapRaw,
    page: usize,
}

impl GuardedPages {
    pub fn new(pages: usize) -> Self {
        let page = bald_memory_advice::pages::page_size();
        assert!(page.is_power_of_two() && pages > 0);
        let len = pages.checked_add(2).unwrap().checked_mul(page).unwrap();
        let map = MmapRaw::from(MmapMut::map_anon(len).unwrap());
        for offset in [0, len - page] {
            let ptr = NonNull::new(map.as_mut_ptr().wrapping_add(offset)).unwrap();
            // SAFETY: these are the first and last complete pages of a fresh
            // anonymous mapping. No slice includes either guard.
            unsafe { mprotect(ptr.cast(), page, ProtFlags::PROT_NONE) }.unwrap();
        }
        Self { map, page }
    }

    pub fn bytes(&mut self) -> &mut [u8] {
        // SAFETY: only the middle pages are exposed. They remain writable
        // and exclusively borrowed until the slice expires.
        unsafe { std::slice::from_raw_parts_mut(self.map.as_mut_ptr().add(self.page), self.map.len() - 2 * self.page) }
    }
}
