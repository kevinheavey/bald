use bald_elf_abi::Shdr;

/// The header fields later passes filter on, four to a cache line: a
/// pass over many objects reads these instead of the 64-byte headers,
/// which at scale have left the cache since the parse.
///
/// `flags` holds `sh_flags` with the alignment's log2 in bits 12..17, which
/// ELF reserves (below the OS- and processor-specific masks).
#[repr(C)]
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct SectionFact {
    offset: u32,
    size: u32,
    flags: u32,
    kind: u32,
}

const ALIGN_SHIFT: u32 = 12;
const ALIGN_MASK: u32 = 31 << ALIGN_SHIFT;
/// The reserved flag bits: a header using any keeps no facts.
const RESERVED: u64 = 0xff << ALIGN_SHIFT;

impl SectionFact {
    /// The fact, if every field fits.
    #[inline]
    pub fn of(header: &Shdr) -> Option<Self> {
        let align = header.sh_addralign.max(1);
        if !align.is_power_of_two() || header.sh_flags & RESERVED != 0 {
            return None;
        }
        Some(Self {
            offset: u32::try_from(header.sh_offset).ok()?,
            size: u32::try_from(header.sh_size).ok()?,
            flags: u32::try_from(header.sh_flags).ok()? | (align.trailing_zeros() << ALIGN_SHIFT),
            kind: header.sh_type,
        })
    }

    #[inline]
    fn flags(self) -> u64 {
        u64::from(self.flags & !ALIGN_MASK)
    }

    #[inline]
    fn align(self) -> u64 {
        1 << ((self.flags & ALIGN_MASK) >> ALIGN_SHIFT)
    }
}

/// Section facts, valid only for the exact header table they were recorded
/// from: an object whose headers are replaced (section edits) reads its new
/// headers instead. Empty when some header has a field that does not fit.
#[derive(Clone, Copy, Debug, Default)]
pub struct SectionFacts<'link> {
    headers: usize,
    rows: &'link [SectionFact],
}

impl<'link> SectionFacts<'link> {
    /// Fill `out` (one slot per header) from `headers`.
    pub fn record(headers: &[Shdr], out: &'link mut [SectionFact]) -> Self {
        if out.len() != headers.len() {
            return Self::default();
        }
        for (slot, header) in out.iter_mut().zip(headers) {
            let Some(fact) = SectionFact::of(header) else {
                return Self::default();
            };
            *slot = fact;
        }
        Self { headers: headers.as_ptr() as usize, rows: out }
    }

    /// The facts, if they describe exactly `headers`.
    #[inline]
    pub fn for_headers(self, headers: &[Shdr]) -> Option<&'link [SectionFact]> {
        (self.headers == headers.as_ptr() as usize && self.rows.len() == headers.len()).then_some(self.rows)
    }
}

/// One object's section facts, read from its facts when they describe its
/// headers and from the headers otherwise.
#[derive(Clone, Copy)]
pub struct Sections<'a> {
    headers: &'a [Shdr],
    rows: Option<&'a [SectionFact]>,
}

impl<'a> Sections<'a> {
    #[inline]
    pub fn new(headers: &'a [Shdr], facts: SectionFacts<'a>) -> Self {
        Self { headers, rows: facts.for_headers(headers) }
    }

    #[inline]
    pub fn len(self) -> usize {
        self.headers.len()
    }

    #[inline]
    pub fn is_empty(self) -> bool {
        self.headers.is_empty()
    }

    #[inline]
    pub fn flags(self, index: usize) -> u64 {
        match self.rows {
            Some(rows) => rows[index].flags(),
            None => self.headers[index].sh_flags,
        }
    }

    #[inline]
    pub fn kind(self, index: usize) -> u32 {
        match self.rows {
            Some(rows) => rows[index].kind,
            None => self.headers[index].sh_type,
        }
    }

    #[inline]
    pub fn size(self, index: usize) -> u64 {
        match self.rows {
            Some(rows) => u64::from(rows[index].size),
            None => self.headers[index].sh_size,
        }
    }

    /// `sh_addralign`, at least one.
    #[inline]
    pub fn align(self, index: usize) -> u64 {
        match self.rows {
            Some(rows) => rows[index].align(),
            None => self.headers[index].sh_addralign.max(1),
        }
    }

    /// Type, file offset and size of section `index`, or None out of range.
    #[inline]
    pub fn located(self, index: usize) -> Option<(u32, u64, u64)> {
        match self.rows {
            Some(rows) => rows.get(index).map(|row| (row.kind, u64::from(row.offset), u64::from(row.size))),
            None => self.headers.get(index).map(|header| (header.sh_type, header.sh_offset, header.sh_size)),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn header(offset: u64, size: u64, flags: u64, kind: u32) -> Shdr {
        Shdr { sh_offset: offset, sh_size: size, sh_flags: flags, sh_type: kind, ..bytemuck::Zeroable::zeroed() }
    }

    #[test]
    fn facts_mirror_their_own_headers_only() {
        let mut headers = [header(64, 16, 6, 1), header(80, 8, 2, 8)];
        headers[0].sh_addralign = 16;
        let mut out = [SectionFact::default(); 2];
        let facts = SectionFacts::record(&headers, &mut out);
        let sections = Sections::new(&headers, facts);
        assert!(facts.for_headers(&headers).is_some());
        assert_eq!((sections.flags(0), sections.kind(1), sections.size(0)), (6, 8, 16));
        assert_eq!((sections.align(0), sections.align(1)), (16, 1));
        assert_eq!(sections.located(1), Some((8, 80, 8)));
        assert_eq!(sections.located(2), None);
        let replaced = [header(64, 16, 2, 8), header(80, 8, 2, 8)];
        let sections = Sections::new(&replaced, facts);
        assert_eq!((sections.flags(0), sections.kind(0)), (2, 8));
    }

    #[test]
    fn reserved_flags_or_odd_alignment_leave_no_facts() {
        let mut headers = [header(64, 16, 6 | 0x1000, 1)];
        let mut out = [SectionFact::default(); 1];
        assert!(SectionFacts::record(&headers, &mut out).for_headers(&headers).is_none());
        headers[0].sh_flags = 6;
        headers[0].sh_addralign = 12;
        assert!(SectionFacts::record(&headers, &mut out).for_headers(&headers).is_none());
    }

    #[test]
    fn a_wide_field_leaves_no_facts() {
        let headers = [header(64, 16, 6, 1), header(1 << 32, 8, 2, 1)];
        let mut out = [SectionFact::default(); 2];
        let facts = SectionFacts::record(&headers, &mut out);
        assert!(facts.for_headers(&headers).is_none());
        let sections = Sections::new(&headers, facts);
        assert_eq!(sections.located(1), Some((1, 1 << 32, 8)));
    }
}
