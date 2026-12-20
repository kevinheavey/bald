//! Transparent huge-page policy for a live region. No operation here
//! reads, writes, discards, or changes access to the mapped bytes.
use std::ffi::c_void;
use std::marker::PhantomData;
use std::sync::atomic::AtomicUsize;

#[derive(Clone, Copy)]
pub struct Pages<'a> {
    address: *mut c_void,
    bytes: usize,
    live: PhantomData<&'a ()>,
}

#[cfg(unix)]
impl super::reservation::Reservation {
    /// Borrow the reservation for page policy only, regardless of permissions.
    ///
    /// ```compile_fail,E0597
    /// use bald_memory_advice::reservation::Reservation;
    /// let pages = {
    ///     let region = Reservation::anonymous(4096).unwrap();
    ///     region.pages()
    /// };
    /// pages.advise_arena();
    /// ```
    #[inline]
    pub fn pages(&self) -> Pages<'_> {
        Pages { address: self.address().cast(), bytes: self.size(), live: PhantomData }
    }
}

impl<'a> Pages<'a> {
    /// # Safety
    /// The page-aligned range must remain mapped and available for page
    /// policy changes for all of `'a`. Ownership stays with the caller.
    #[inline]
    pub unsafe fn from_raw(address: *mut c_void, bytes: usize) -> Self {
        Self { address, bytes, live: PhantomData }
    }

    #[inline]
    pub fn advise_arena(self) {
        if !super::ARENA_HUGE_PAGES {
            return;
        }
        #[cfg(target_os = "linux")]
        super::pressure::poll();
        self.advise(&super::ARENA);
    }

    #[inline]
    pub(super) fn advise(self, budget: &AtomicUsize) {
        #[cfg(target_os = "linux")]
        {
            // Each call takes the mmap lock for writing. With THP off it changes nothing.
            if super::THP_OFF.load(std::sync::atomic::Ordering::Relaxed) {
                return;
            }
            let granted = super::claim(budget, self.bytes);
            if granted > 0 {
                Self { bytes: granted, ..self }.prefer_huge();
            }
            if granted < self.bytes {
                self.suffix(granted).prefer_small();
            }
        }
        #[cfg(not(target_os = "linux"))]
        let _ = (self.address, self.bytes, budget);
    }
}

#[cfg(target_os = "linux")]
impl Pages<'_> {
    #[inline]
    fn suffix(self, offset: usize) -> Self {
        debug_assert!(offset <= self.bytes);
        Self { address: self.address.wrapping_byte_add(offset), bytes: self.bytes - offset, ..self }
    }

    /// Keep a populated first huge page intact. Only split an aligned region.
    #[inline]
    pub fn after_first_huge_page(self) -> Option<Self> {
        (self.bytes > super::HUGE && self.address.addr().is_multiple_of(super::HUGE)).then(|| self.suffix(super::HUGE))
    }

    #[inline]
    pub fn prefer_huge(self) -> bool {
        self.set_huge(true)
    }

    #[inline]
    pub fn prefer_small(self) -> bool {
        self.set_huge(false)
    }

    #[inline]
    fn set_huge(self, huge: bool) -> bool {
        let policy = if huge { libc::MADV_HUGEPAGE } else { libc::MADV_NOHUGEPAGE };
        // SAFETY: the borrow covers this live range. Both policies are
        // non-destructive and can be applied while allocations are in use.
        unsafe { libc::madvise(self.address, self.bytes, policy) == 0 }
    }
}

#[cfg(all(test, target_os = "linux"))]
#[test]
fn deferral_preserves_the_first_aligned_page_and_the_region_end() {
    use super::{HUGE, reservation::Reservation};
    let region = Reservation::anonymous(4 * HUGE).unwrap().trim_for_arena().unwrap();
    let pages = region.pages();
    let tail = pages.after_first_huge_page().unwrap();
    assert_eq!((tail.address, tail.bytes), (pages.address.wrapping_byte_add(HUGE), 2 * HUGE));
    assert!(pages.suffix(4096).after_first_huge_page().is_none());
    assert!(pages.suffix(2 * HUGE).after_first_huge_page().is_none());
    // Kernels without THP support may reject either hint.
    tail.prefer_small();
    pages.prefer_huge();
}
