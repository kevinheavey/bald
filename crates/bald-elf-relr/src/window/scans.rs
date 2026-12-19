// One arbitrary loop head of a fixed slice. A duplicate step can read
// one cell and a pair step at most two. Materialize those cells only.
// The length remains the length of the whole slice, including any tail.
use super::{Cursor, EvenAddress, Input, Scan, SortedSites, Window};

const MAX: usize = isize::MAX as usize / 8;

// X100 assumes exactly these bounds when it chooses a completed scan.
// Check them on the actual cursor exits, independently of its traversal.
pub(super) fn span(n: usize, remaining: usize) -> bool {
    n > 0 && n <= remaining
}

pub(super) fn literal_word<const W: u64>(base: u64) -> bool {
    base & 1 == 0 && (W == 8 || base <= u64::from(u32::MAX))
}

pub(super) fn payload<const W: u64>(bits: u64) -> bool {
    bits != 0 && bits >> (8 * W - 1) == 0
}

fn pending<const W: u64>(start: usize, at: usize, len: usize, mask: u64) -> bool {
    start <= at && at <= len && (at - start) % 2 == 0 && if at == start { mask == 0 } else { payload::<W>(mask) }
}

#[derive(Clone, Copy)]
struct Segment<'a> {
    len: usize,
    start: usize,
    base: SortedSites<'a>,
    at: usize,
    cells: &'a [u64],
    cursor: u64,
    mask: u64,
    entered: bool,
    reads: usize,
}

impl std::ops::Index<usize> for Segment<'_> {
    type Output = u64;

    fn index(&self, i: usize) -> &u64 {
        assert!(i == self.start && i < self.len);
        &self.base[0]
    }
}

impl Input for Segment<'_> {
    fn len(self) -> usize {
        self.len
    }
}

impl Segment<'_> {
    // Independent of the rotate-and-compare used by Bitmap::insert.
    // X65–X67 relate the modular cursor to the mathematical address.
    fn prefix<const W: u64>(&self) -> (usize, u64) {
        let mut mask = self.mask;
        let mut end = self.at;
        for &site in self.cells {
            let distance = site.wrapping_sub(self.cursor);
            if distance % W != 0 || distance >= W * (8 * W - 1) {
                break;
            }
            mask |= 1 << (distance / W);
            end += 1;
        }
        (end, mask)
    }
}

impl Scan for Segment<'_> {
    fn read(&mut self, i: usize) -> Option<u64> {
        assert!(self.entered && i == self.at + self.reads);
        assert!(i <= self.len && (i == self.len || self.reads < self.cells.len()));
        self.reads += 1;
        let mut cells = SortedSites::view(self.cells);
        cells.read(i - self.at)
    }

    // The first call checks the base case, then picks an arbitrary prefix.
    // A second call checks the inductive step and ends that path. Exits
    // continue through Cursor and are checked in the caller.
    fn duplicate_head(&mut self, next: &mut usize) {
        if self.entered {
            assert!(self.reads == 1 && self.cells.first() == Some(&self.base[0]));
            assert!(*next == self.at + 1 && *next <= self.len);
            kani::cover!(*next == MAX, "duplicate reaches the slice limit");
            kani::assume(false);
        }
        assert!(*next == self.start + 1 && *next <= self.len);
        // The skipped prefix consists entirely of copies of the base.
        *next = self.at;
        self.entered = true;
    }

    fn pair_head<const W: u64>(&mut self, next: &mut usize, w: &mut Window<W>) {
        assert!(w.cursor.get() == self.cursor);
        if self.entered {
            let (end, mask) = self.prefix::<W>();
            assert!(self.reads == 2 && end == self.at + 2);
            assert!(*next == end && end <= self.len && w.bitmap.0 == mask);
            assert!(pending::<W>(self.start, end, self.len, mask));
            kani::cover!(end == MAX && self.mask == mask, "last pair repeats marked sites");
            kani::assume(false);
        }
        assert!(*next == self.start && w.bitmap.0 == 0);
        *next = self.at;
        w.bitmap.0 = self.mask;
        self.entered = true;
    }
}

fn literal<const W: u64>() {
    let (start, len, at): (usize, usize, usize) = kani::any();
    kani::assume(start <= len && len <= MAX);
    kani::assume(if start == len { at == len } else { start < at && at <= len });
    let (base, other): (u64, u64) = kani::any();
    kani::assume(base <= other && (base | other) & 1 == 0);
    kani::assume(W == 8 || other <= u64::from(u32::MAX));
    let cells = [other];
    let literal = [base];
    let sites = Segment {
        start,
        len,
        at,
        base: SortedSites::singleton(&literal),
        cells: &cells[..usize::from(at < len)],
        cursor: 0,
        mask: 0,
        entered: false,
        reads: 0,
    };
    let mut input = Cursor { sites, index: start };
    let Some((address, window)) = input.literal::<W>() else {
        assert!(start == len && input.index == len);
        kani::cover!(len == MAX, "literal at end");
        return;
    };
    assert!(address.get() == base && input.index == at);
    assert!(span(input.index - start, len - start) && literal_word::<W>(address.get()));
    assert!(at == len || other > base);
    assert!(window.cursor.get() == base.wrapping_add(W) && window.bitmap.0 == 0);
    kani::cover!(at - start > 65535 && at < len, "long run stops before the next literal or slot");
}

fn bitmap<const W: u64>() {
    let (start, len, at): (usize, usize, usize) = kani::any();
    kani::assume(len <= MAX);
    let (a, b, cursor, mask): (u64, u64, u64, u64) = kani::any();
    kani::assume(a <= b && (a | b | cursor) & 1 == 0 && (W == 8 || b <= u64::from(u32::MAX)));
    // Any prefix OR, including masks with an arbitrary number of duplicates.
    kani::assume(pending::<W>(start, at, len, mask));
    let cells = [a, b];
    let sites = Segment {
        start,
        len,
        at,
        base: SortedSites::singleton(&[0]),
        cells: &cells[..(len - at).min(2)],
        cursor,
        mask,
        entered: false,
        reads: 0,
    };
    let mut input = Cursor { sites, index: start };
    let mut window = Window::<W>::new(EvenAddress::literal(cursor));
    input.fill(&mut window);
    let (end, bits) = sites.prefix::<W>();
    assert!(end < at + 2 && input.index == end);
    assert!(window.cursor.get() == cursor && window.bitmap.0 == bits);
    assert!(start <= end && end <= len && (end == start) == (bits == 0));
    if bits != 0 {
        assert!(span(end - start, len - start) && payload::<W>(bits));
    }
    let word = window.flush();
    assert!(word == (end > start).then_some(bits * 2 + 1));
    let advance = if end > start { W * (8 * W - 1) } else { 0 };
    assert!(window.cursor.get() == cursor.wrapping_add(advance) && window.bitmap.0 == 0);
    kani::cover!(end == start && end < len, "refusal leaves the literal pending");
    kani::cover!(end == at + 1 && end < len && at - start > 65535, "second site refused after a long prefix");
    kani::cover!(end == MAX && at + 1 == end, "odd tail at maximum length");
}

#[kani::proof]
#[kani::unwind(3)]
fn literal_scan_consumes_exactly_the_equal_prefix() {
    literal::<4>();
    literal::<8>();
}

#[kani::proof]
#[kani::unwind(3)]
fn bitmap_scan_consumes_exactly_the_encodable_prefix() {
    bitmap::<4>();
    bitmap::<8>();
}
