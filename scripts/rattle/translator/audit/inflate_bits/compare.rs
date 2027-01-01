impl<'a> BitReader<'a> {
    /// The caller supplies at least eight available input bytes.
    pub unsafe fn fast(&mut self, n: u8) -> u64 {
        unsafe { self.refill() };
        let value = self.bits(n as usize);
        self.drop_bits(n);
        self.return_unused_bytes();
        value
    }

    pub fn slow(&mut self, n: u8) -> Result<u64, ReturnCode> {
        self.need_bits(n as usize)?;
        let value = self.bits(n as usize);
        self.drop_bits(n);
        Ok(value)
    }

    /// Follow the speculative refill pattern of inflate_fast_help_impl.
    /// Widths stand in for table decisions. No Huffman lookup is assumed.
    pub unsafe fn codes(&mut self, widths: &[u8], output: &mut [u64]) -> usize {
        unsafe { self.refill() };
        let mut i = 0;
        while i < widths.len() {
            if self.bytes_remaining_including_buffer() < 15 {
                break;
            }
            let bits = self.bits_in_buffer();
            let hold = self.hold();
            unsafe { self.refill() };
            let n = widths[i];
            output[i] = if bits >= n { hold & ((1u64 << n) - 1) } else { self.bits(n as usize) };
            self.drop_bits(n);
            i += 1;
        }
        self.return_unused_bytes();
        i
    }
}
