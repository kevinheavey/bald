//! Borrow a byte string whose 32-bit length shares a word with another
//! field, as in the global symbol and merge fragment tables.
use std::marker::PhantomData;
use std::ptr::NonNull;

/// A global symbol's name, with the length stored separately.
pub type NamePtr<'link> = BytePtr<'link>;

/// The start of a byte slice borrowed for `'link`.
#[derive(Clone, Copy)]
pub struct BytePtr<'link> {
    start: NonNull<u8>,
    life: PhantomData<&'link [u8]>,
}

// SAFETY: a BytePtr only ever reads the immutable bytes of a `&'link [u8]`,
// which are themselves Send and Sync.
unsafe impl Send for BytePtr<'_> {}
// SAFETY: as above.
unsafe impl Sync for BytePtr<'_> {}

impl<'link> BytePtr<'link> {
    /// Split a byte slice into a pointer and a 32-bit length.
    #[inline]
    pub fn try_new(bytes: &'link [u8]) -> Option<(Self, u32)> {
        let len = u32::try_from(bytes.len()).ok()?;
        Some((Self { start: NonNull::from(bytes).cast(), life: PhantomData }, len))
    }

    #[inline]
    pub fn new(bytes: &'link [u8]) -> (Self, u32) {
        Self::try_new(bytes).expect("byte slice longer than 4 GiB")
    }

    /// Reconstruct the original byte slice.
    /// # Safety
    /// `len` must be the length returned alongside this pointer by `new` or `try_new`.
    #[inline]
    pub unsafe fn get(self, len: u32) -> &'link [u8] {
        // SAFETY: `start` and `len` describe one live `&'link [u8]`.
        unsafe { std::slice::from_raw_parts(self.start.as_ptr(), len as usize) }
    }
}
