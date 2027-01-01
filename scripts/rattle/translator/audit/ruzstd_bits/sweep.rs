/// Verify a sequence of optimized three-field reads against the entire bit string.
pub fn sweep(source: &[u8], widths: &[u8], output: &mut [u64]) -> isize {
    let mut r = BitReaderReversed::new(source);
    let mut i = 0;
    while i < widths.len() {
        let (a, b, c) = r.get_bits_triple(widths[i], widths[i + 1], widths[i + 2]);
        output[i] = a;
        output[i + 1] = b;
        output[i + 2] = c;
        i += 3;
    }
    r.bits_remaining()
}
