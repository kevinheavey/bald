//! An owning ELF table. Only the producer ever reads the vector itself.
//! On Linux x86-64 the 24-byte C aggregate travels by memory in both
//! directions. Moving its opaque storage preserves padding and provenance.
use super::EntrySize;
use std::mem::{ManuallyDrop, MaybeUninit};

#[repr(C)]
struct Raw {
    storage: [MaybeUninit<usize>; 3],
}

#[repr(C)]
struct View {
    data: *const u64,
    len: usize,
}

#[link(name = "bald_relr")]
unsafe extern "C" {
    fn bald_relr_encode(sites: *mut u64, len: usize, width: u64) -> Raw;
    fn bald_relr_view(words: &Raw) -> View;
    fn bald_relr_release(words: Raw);
}

#[repr(transparent)]
pub struct Encoded(ManuallyDrop<Raw>);

// SAFETY: the image owns immutable u64s, supports concurrent immutable
// views and permits release on any worker. No thread-local borrow escapes.
// A live shared borrow prevents the owner from moving or being released.
unsafe impl Send for Encoded {}
unsafe impl Sync for Encoded {}

impl Encoded {
    #[inline]
    pub fn encode(sites: &mut [u64], size: EntrySize) -> Self {
        // SAFETY: EntrySize only constructs the two ELF word widths.
        // The slice is exclusive until return. The producer retains no
        // references, sorts in place and returns its separate output.
        Self(ManuallyDrop::new(unsafe { bald_relr_encode(sites.as_mut_ptr(), sites.len(), size.bytes()) }))
    }

    #[inline]
    pub fn len(&self) -> usize {
        self.as_ref().len()
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.as_ref().is_empty()
    }
}

impl AsRef<[u64]> for Encoded {
    #[inline]
    fn as_ref(&self) -> &[u64] {
        // SAFETY: this owner still holds the complete, unchanged return
        // value. Each returned view borrows the same initialized storage.
        let view = unsafe { bald_relr_view(&self.0) };
        if view.len == 0 {
            return &[];
        }
        assert!(!view.data.is_null() && view.data.is_aligned());
        assert!(view.len <= isize::MAX as usize / size_of::<u64>());
        // SAFETY: release cannot run during the borrow and no mutator exists.
        unsafe { std::slice::from_raw_parts(view.data, view.len) }
    }
}

impl Drop for Encoded {
    fn drop(&mut self) {
        // SAFETY: return the unchanged aggregate once to its producing image.
        unsafe { bald_relr_release(ManuallyDrop::take(&mut self.0)) }
    }
}

const _: () = {
    assert!(size_of::<Raw>() == 24 && align_of::<Raw>() == 8);
    assert!(size_of::<View>() == 16 && align_of::<View>() == 8);
    assert!(std::mem::offset_of!(View, data) == 0);
    assert!(std::mem::offset_of!(View, len) == 8);
    assert!(size_of::<Option<Encoded>>() == size_of::<Option<Vec<u64>>>() + 8);
};
