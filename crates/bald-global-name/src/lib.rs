//! Borrow a byte string whose 32-bit length shares a word with another
//! field, as in the global symbol and merge fragment tables.
use std::marker::PhantomData;
use std::ptr::NonNull;

/// Reuse the symbol name representation for arbitrary borrowed byte strings.
pub type BytePtr<'link> = NamePtr<'link>;

/// The start of a global symbol's name, with its length stored separately.
#[derive(Clone, Copy)]
pub struct NamePtr<'link> {
    start: NonNull<u8>,
    life: PhantomData<&'link [u8]>,
}

// SAFETY: a NamePtr only ever reads the immutable bytes of a `&'link [u8]`,
// which are themselves Send and Sync.
unsafe impl Send for NamePtr<'_> {}
// SAFETY: as above.
unsafe impl Sync for NamePtr<'_> {}

impl<'link> NamePtr<'link> {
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
