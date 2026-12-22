use crate::SharedMut;
use std::ops::{Index, IndexMut, Range};

/// An output image that section writers index by file offset.
///
/// Several writers can hold handles to one image at once, so a handle never
/// forms a reference to the whole of it: each access borrows only the bytes
/// it names. For the same reason there is no `out[start..]`.
pub struct ImageMut<'a> {
    bytes: SharedMut<'a, u8>,
}

impl<'a> ImageMut<'a> {
    /// A handle to an image nothing else can access.
    #[inline]
    pub fn new(bytes: &'a mut [u8]) -> Self {
        Self { bytes: SharedMut::new(bytes) }
    }

    /// A handle to an image other writers may be using.
    ///
    /// # Safety
    ///
    /// While this handle is in use, no range accessed through it may overlap
    /// a range accessed at the same time through `bytes`, a copy of it or
    /// another handle, unless both only read.
    #[inline]
    pub unsafe fn from_shared(bytes: SharedMut<'a, u8>) -> Self {
        Self { bytes }
    }

    /// The image for a pass whose workers borrow their own ranges.
    #[inline]
    pub fn shared(&mut self) -> SharedMut<'_, u8> {
        self.bytes
    }

    #[inline(always)]
    pub fn len(&self) -> usize {
        self.bytes.len()
    }

    #[inline(always)]
    pub fn is_empty(&self) -> bool {
        self.bytes.is_empty()
    }

    #[inline(always)]
    pub fn get(&self, range: Range<usize>) -> Option<&[u8]> {
        if range.start > range.end || range.end > self.len() {
            return None;
        }
        // SAFETY: the range is in bounds of initialized bytes. This handle's
        // own borrows follow `&self`; its constructor excludes the others.
        Some(unsafe { std::slice::from_raw_parts(self.bytes.as_mut_ptr().add(range.start), range.len()) })
    }

    #[inline(always)]
    pub fn get_mut(&mut self, range: Range<usize>) -> Option<&mut [u8]> {
        if range.start > range.end || range.end > self.len() {
            return None;
        }
        // SAFETY: as in `get`, with `&mut self` making the borrow exclusive.
        Some(unsafe { self.bytes.range(range) })
    }
}

#[cold]
#[inline(never)]
#[track_caller]
fn out_of_bounds(range: Range<usize>, len: usize) -> ! {
    panic!("range {range:?} out of bounds of an image of {len} bytes")
}

impl Index<Range<usize>> for ImageMut<'_> {
    type Output = [u8];
    #[inline(always)]
    #[track_caller]
    fn index(&self, range: Range<usize>) -> &[u8] {
        match self.get(range.clone()) {
            Some(bytes) => bytes,
            None => out_of_bounds(range, self.len()),
        }
    }
}

impl IndexMut<Range<usize>> for ImageMut<'_> {
    #[inline(always)]
    #[track_caller]
    fn index_mut(&mut self, range: Range<usize>) -> &mut [u8] {
        let len = self.len();
        match self.get_mut(range.clone()) {
            Some(bytes) => bytes,
            None => out_of_bounds(range, len),
        }
    }
}

impl Index<usize> for ImageMut<'_> {
    type Output = u8;
    #[inline(always)]
    #[track_caller]
    fn index(&self, at: usize) -> &u8 {
        &self[at..at.saturating_add(1)][0]
    }
}

impl IndexMut<usize> for ImageMut<'_> {
    #[inline(always)]
    #[track_caller]
    fn index_mut(&mut self, at: usize) -> &mut u8 {
        &mut self[at..at.saturating_add(1)][0]
    }
}
