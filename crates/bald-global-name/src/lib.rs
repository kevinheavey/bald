//! Borrow a byte string whose 32-bit length shares a word with another
//! field, as in the global symbol and merge fragment tables.
use std::marker::PhantomData;
use std::ptr::NonNull;

/// A `&'link [u8]` of at most 4 GiB in 12 bytes. The four-byte alignment lets
/// a neighbouring field take the rest of the second word.
#[derive(Clone, Copy)]
#[repr(C, packed(4))]
pub struct ShortBytes<'link> {
    start: NonNull<u8>,
    len: u32,
    life: PhantomData<&'link [u8]>,
}

const _: () = assert!(size_of::<ShortBytes<'_>>() == size_of::<usize>() + 4);

// SAFETY: a ShortBytes only ever reads the immutable bytes of a `&'link [u8]`,
// which are themselves Send and Sync.
unsafe impl Send for ShortBytes<'_> {}
// SAFETY: as above.
unsafe impl Sync for ShortBytes<'_> {}

impl<'link> ShortBytes<'link> {
    #[inline]
    pub fn try_new(bytes: &'link [u8]) -> Option<Self> {
        let len = u32::try_from(bytes.len()).ok()?;
        Some(Self { start: NonNull::from(bytes).cast(), len, life: PhantomData })
    }

    #[inline]
    pub fn new(bytes: &'link [u8]) -> Self {
        Self::try_new(bytes).expect("byte slice longer than 4 GiB")
    }

    #[inline]
    pub fn len(self) -> u32 {
        self.len
    }

    #[inline]
    pub fn is_empty(self) -> bool {
        self.len == 0
    }

    /// The original byte slice.
    #[inline]
    pub fn get(self) -> &'link [u8] {
        // SAFETY: `try_new` took both fields from one live `&'link [u8]`.
        unsafe { std::slice::from_raw_parts({ self.start }.as_ptr(), self.len as usize) }
    }
}

#[cfg(test)]
mod tests {
    use super::ShortBytes;

    #[test]
    fn keeps_the_slice_at_any_four_byte_offset() {
        #[repr(C)]
        struct Row<'a>(u32, ShortBytes<'a>, ShortBytes<'a>);
        let (name, empty) = (*b"name", []);
        let row = Row(7, ShortBytes::new(&name), ShortBytes::new(&empty));
        assert_eq!((row.0, row.1.get(), row.2.get()), (7, &name[..], &empty[..]));
        assert_eq!(row.1.get().as_ptr(), name.as_ptr());
        assert_eq!(row.1.len(), 4);
    }
}
