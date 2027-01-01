// Use a sized, borrowing WriteBuf for the [u8] instantiation of the
// external generic. No allocation and no change to the target buffer.
struct SliceWriter<'a>(&'a mut [u8]);

unsafe impl zstd_safe::WriteBuf for SliceWriter<'_> {
    fn as_slice(&self) -> &[u8] {
        self.0
    }
    fn capacity(&self) -> usize {
        self.0.len()
    }
    fn as_mut_ptr(&mut self) -> *mut u8 {
        self.0.as_mut_ptr()
    }
    unsafe fn filled_until(&mut self, n: usize) {
        unsafe { <[u8] as zstd_safe::WriteBuf>::filled_until(self.0, n) }
    }
}

fn decompress_slice(out: &mut [u8], frame: &[u8]) -> zstd_safe::SafeResult {
    zstd_safe::decompress(&mut SliceWriter(out), frame)
}
