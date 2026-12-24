//! Which code addresses the FDEs of a link name, to see that no two are equal.

/// The lowest and highest code address of some FDEs, from the start of an output section.
#[derive(Clone, Copy)]
pub struct Span {
    pub section: usize,
    pub low: u64,
    pub high: u64,
}

/// Add the FDEs of `incoming` to a span of the same section. Returns whether they all follow
/// those of the span, or `None` if `slot` is no span of that section.
#[inline]
pub fn extend(spans: &mut [Span], slot: usize, incoming: &Span) -> Option<bool> {
    if slot >= spans.len() || spans[slot].section != incoming.section {
        return None;
    }
    let follows = spans[slot].high < incoming.low;
    spans[slot].high = incoming.high;
    Some(follows)
}

/// FDEs whose code starts at increasing distances from one symbol.
#[derive(Clone, Copy)]
pub struct Starts {
    pub first: i64,
    pub last: i64,
    /// Where the code of the last FDE ends, with `ranges`.
    pub end: i64,
    /// Whether the code of one FDE must end before the next one starts.
    pub ranges: bool,
    pub count: usize,
}

impl Starts {
    #[inline(always)]
    pub fn new(first: i64, ranges: bool) -> Self {
        Self { first, last: first, end: first, ranges, count: 0 }
    }

    /// Count an FDE. Returns whether it starts after the last one.
    #[inline(always)]
    pub fn follow(&mut self, start: i64) -> bool {
        let follows = self.count == 0 || self.last < start;
        self.last = start;
        self.count += 1;
        follows
    }

    /// Set the length of the code of the FDE counted last. Returns whether it is known, not
    /// zero, and apart from the code before it.
    #[inline(always)]
    pub fn extent(&mut self, extent: Option<u64>) -> bool {
        let Some(size) = extent else {
            return false;
        };
        if !self.ranges {
            return size != 0;
        }
        let apart = self.count <= 1 || self.end <= self.last;
        // Not after `last` if the sum overflows or the size is zero.
        self.end = self.last.wrapping_add(size as i64);
        apart && self.last < self.end
    }

    /// The distance of the last byte that must lie in the section of the symbol.
    #[inline(always)]
    pub fn high(&self) -> i64 {
        if self.ranges { self.end.wrapping_sub(1) } else { self.last }
    }
}

/// The offset in the output section of a place `addend` bytes after a symbol, which lies at
/// `value` of an input section with `size` bytes at `base`. `None` outside the input section.
#[inline(always)]
pub fn place(base: u64, value: u64, size: u64, addend: i64) -> Option<u64> {
    let offset = value.checked_add_signed(addend)?;
    if offset >= size {
        return None;
    }
    base.checked_add(offset)
}

/// Whether each range starts after the last address of the one before it.
#[inline]
pub fn apart(ranges: &[(u64, u64)]) -> bool {
    let mut at = 1;
    while at < ranges.len() {
        if ranges[at].0 <= ranges[at - 1].1 {
            return false;
        }
        at += 1;
    }
    true
}

#[cfg(test)]
mod tests {
    use super::{Span, Starts, apart, extend, place};

    #[test]
    fn ranges_share_no_address() {
        assert!(apart(&[]) && apart(&[(4, 4)]) && apart(&[(4, 6), (7, 7), (8, 9)]));
        assert!(!apart(&[(4, 6), (6, 7)]) && !apart(&[(1, 2), (4, 9), (5, 6)]));
    }

    #[test]
    fn a_span_grows_only_with_its_own_section() {
        let mut spans = [Span { section: 3, low: 4, high: 9 }];
        assert_eq!(extend(&mut spans, 0, &Span { section: 2, low: 10, high: 12 }), None);
        assert_eq!(extend(&mut spans, 1, &Span { section: 3, low: 10, high: 12 }), None);
        assert_eq!(extend(&mut spans, 0, &Span { section: 3, low: 10, high: 12 }), Some(true));
        assert_eq!(extend(&mut spans, 0, &Span { section: 3, low: 12, high: 13 }), Some(false));
        assert_eq!(spans[0].low, 4);
    }

    #[test]
    fn code_must_not_overlap() {
        let mut starts = Starts::new(0, true);
        assert!(starts.follow(0) && starts.extent(Some(8)));
        assert!(starts.follow(8) && starts.extent(Some(4)));
        assert_eq!((starts.high(), starts.count), (11, 2));
        assert!(starts.follow(11) && !starts.extent(Some(4)));
        assert!(!starts.follow(11));
        assert!(!starts.extent(Some(0)) && !starts.extent(None));
        let mut starts = Starts::new(0, false);
        assert!(starts.follow(0) && starts.extent(Some(8)) && starts.follow(4) && starts.extent(Some(8)));
        assert_eq!(starts.high(), 4);
        let mut starts = Starts::new(-5, true);
        assert!(starts.follow(-5) && starts.extent(Some(1 << 63)) && !starts.extent(Some(u64::MAX)));
    }

    #[test]
    fn a_place_lies_in_its_input_section() {
        assert_eq!(place(0x100, 8, 16, -8), Some(0x100));
        assert_eq!(place(0x100, 8, 16, 7), Some(0x10f));
        assert_eq!(place(0x100, 8, 16, 8), None);
        assert_eq!(place(0x100, 8, 16, -9), None);
        assert_eq!(place(u64::MAX, 8, 16, -7), None);
    }
}
