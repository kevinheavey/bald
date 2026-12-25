use bald_elf_abi::Shdr;

/// Section sizes, valid only for the exact header table they were recorded
/// from: an object whose headers are replaced (section edits) reads its new
/// headers instead. `u16::MAX` means "read the header" (a larger section).
#[derive(Clone, Copy, Debug, Default)]
pub struct SectionSizes<'link> {
    headers: usize,
    sizes: &'link [u16],
}

impl<'link> SectionSizes<'link> {
    /// Fill `out` (one slot per header) from `headers`.
    // A call of its own: inlined into the parser, the loop takes twice the instructions.
    #[inline(never)]
    pub fn record(headers: &[Shdr], out: &'link mut [u16]) -> Self {
        let address = headers.as_ptr() as usize;
        if out.len() != headers.len() {
            return Self { headers: address, sizes: &[] };
        }
        for index in 0..headers.len() {
            out[index] = u16::try_from(headers[index].sh_size).unwrap_or(u16::MAX);
        }
        Self { headers: address, sizes: out }
    }

    /// The sizes, if they describe exactly `headers`.
    #[inline]
    pub fn for_headers(self, headers: &[Shdr]) -> Option<&'link [u16]> {
        (self.headers == headers.as_ptr() as usize && self.sizes.len() == headers.len()).then_some(self.sizes)
    }
}
