// Model each completed scan by the word and length it produces. A nonempty
// scan consumes a positive number of sites and determines one data word.
// The next scan may be another bitmap or a new literal, independently of
// how the traversal chooses to call these operations.
use super::{EvenAddress, SortedSites, Window};

#[derive(Default, kani::Arbitrary)]
struct Scans {
    total: usize,
    watch: usize,
    consumed: usize,
    words: usize,
    bitmaps: usize,
    expected: u64,
    cursor: u64,
    bitmap_next: bool,
}

impl Scans {
    fn consume(&mut self, word: u64) {
        assert!(self.consumed < self.total);
        let n: usize = kani::any();
        kani::assume(n > 0 && n <= self.total - self.consumed);
        self.consumed += n;
        if self.words == self.watch {
            self.expected = word;
        }
        self.words += 1;
        self.bitmap_next = self.consumed < self.total && kani::any();
    }

    fn literal<const W: u64>(&mut self) -> Option<(EvenAddress, Window<W>)> {
        assert!(!self.bitmap_next);
        if self.consumed == self.total {
            return None;
        }
        let address: u64 = kani::any();
        kani::assume(address & 1 == 0 && (W == 8 || address <= u64::from(u32::MAX)));
        self.consume(address);
        self.cursor = address.wrapping_add(W);
        let (base, _, window) = Window::literal(SortedSites::singleton(&[address]), 0);
        Some((base, window))
    }

    fn fill<const W: u64>(&mut self, window: &mut Window<W>) {
        assert!(window.cursor.get() == self.cursor && window.bitmap.0 == 0);
        if !self.bitmap_next {
            return;
        }
        let slots = W * 8 - 1;
        let mask: u64 = kani::any();
        kani::assume(mask != 0 && mask >> slots == 0);
        self.consume(mask * 2 + 1);
        self.bitmaps += 1;
        self.cursor = self.cursor.wrapping_add(W * slots);
        window.bitmap.0 = mask;
    }
}

#[derive(Default, kani::Arbitrary)]
struct Output {
    watch: usize,
    len: usize,
    observed: u64,
}

impl Output {
    fn push(&mut self, word: u64) {
        assert!(word != 1);
        if self.len == self.watch {
            self.observed = word;
        }
        self.len += 1;
    }
}

// Explicit induction for the two nested loops. Check each incoming edge
// before generalising the state. A second visit proves the back edge
// and ends that path. An exit follows the real break to the next check.
struct Induction<const W: u64> {
    total: usize,
    watch: usize,
    run_start: Option<usize>,
    window_start: Option<usize>,
}

impl<const W: u64> Induction<W> {
    fn prefix(&self, s: &Scans, o: &Output) -> bool {
        s.total == self.total
            && s.watch == self.watch
            && o.watch == self.watch
            && s.consumed <= self.total
            && s.words <= s.consumed
            && (s.words == 0) == (s.consumed == 0)
            && (s.words == 0 && s.bitmaps == 0 || s.bitmaps < s.words)
            && (self.watch < s.words || s.expected == 0)
            && (self.watch != 0 || s.expected & 1 == 0)
            && s.cursor & 1 == 0
            && (W == 8 || s.expected <= u64::from(u32::MAX))
            && s.expected != 1
            && s.words == o.len
            && s.expected == o.observed
            && (!s.bitmap_next || s.consumed < self.total)
    }

    fn outer(&mut self, s: &mut Scans, o: &mut Output) -> bool {
        assert!(self.prefix(s, o) && !s.bitmap_next);
        if let Some(start) = self.run_start {
            assert!(s.consumed > start);
            kani::cover!(s.consumed < self.total && s.bitmaps > 1, "restart after bitmaps");
            return true;
        }
        (*s, *o) = kani::any();
        kani::assume(self.prefix(s, o) && !s.bitmap_next);
        self.run_start = Some(s.consumed);
        false
    }

    fn inner(&mut self, s: &mut Scans, o: &mut Output, w: &mut Window<W>) -> bool {
        let start = self.run_start.unwrap();
        let valid = |s: &Scans, o: &Output, w: &Window<W>| {
            self.prefix(s, o) && s.consumed > start && w.cursor.get() == s.cursor && w.bitmap.0 == 0
        };
        assert!(s.expected == o.observed);
        assert!(valid(s, o, w));
        if let Some(before) = self.window_start {
            assert!(s.consumed > before);
            kani::cover!(o.len > 65535 && self.watch == o.len - 1 && o.observed & 1 == 1, "late bitmap");
            return true;
        }
        (*s, *o) = kani::any();
        *w = Window::new(EvenAddress(s.cursor));
        kani::assume(valid(s, o, w));
        self.window_start = Some(s.consumed);
        false
    }
}

fn traversal<const W: u64>() {
    let (total, watch): (usize, usize) = kani::any();
    kani::assume(total <= isize::MAX as usize / 8);
    let mut input = Scans { total, watch, ..Scans::default() };
    let mut out = Output { watch, ..Output::default() };
    let mut proof = Induction::<W> { total, watch, run_start: None, window_start: None };
    encode_runs!(input, out, W, proof);
    assert!(input.consumed == total);
    assert!(out.len == input.words && out.len <= total);
    assert!((out.len == 0) == (total == 0));
    assert!(out.observed == input.expected);
    assert!(watch < out.len || out.observed == 0);
    assert!(out.observed != 1);
    assert!(W == 8 || out.observed <= u64::from(u32::MAX));
    kani::cover!(total == 0 && out.len == 0, "empty input");
    kani::cover!(input.bitmaps > 1 && watch == 0 && out.observed & 1 == 0, "initial literal survives");
}

#[kani::proof]
#[kani::unwind(3)]
fn runs_emit_exactly_the_completed_scans() {
    traversal::<4>();
    traversal::<8>();
}
