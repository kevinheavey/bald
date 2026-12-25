//! What every input of a link says of itself in a GNU property, such as that its code can run with IBT.
//! The program may say it only if all of them do.

/// An AND property of the inputs seen so far. Those of one file, which may have several notes, arrive one
/// after another, and the file says what any of them says.
#[derive(Clone, Copy, Debug)]
pub struct Shared {
    /// What all files before the last one say.
    earlier: u32,
    files: usize,
    file: u32,
    bits: u32,
}

impl Shared {
    #[inline]
    pub fn new(file: u32, bits: u32) -> Self {
        Self { earlier: u32::MAX, files: 1, file, bits }
    }

    #[inline]
    pub fn add(&mut self, file: u32, bits: u32) {
        if self.file == file {
            self.bits |= bits;
        } else {
            self.earlier &= self.bits;
            self.files += 1;
            self.file = file;
            self.bits = bits;
        }
    }

    /// The bits that all files have, where the link has so many. A file without the property has none.
    #[inline]
    pub fn finish(self, files: usize) -> u32 {
        if self.files == files { self.earlier & self.bits } else { 0 }
    }
}
