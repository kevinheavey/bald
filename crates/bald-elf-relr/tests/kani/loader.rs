// Run the production traversal, both cursor scans and an independent
// loader in one induction. Observe an arbitrary address throughout.
use super::{Cursor, EvenAddress, Input, Scan, Window, scans::literal_word};

#[derive(Clone, Copy, Default, kani::Arbitrary)]
struct Prefix {
    last: u64,
    seen: bool,
}

impl Prefix {
    fn accept(self, site: u64, query: u64) -> Self {
        Self { last: site, seen: self.seen || site == query }
    }
}

// The loader sees only pushes. Its cursor never wraps, even when the
// encoder's cursor passes the last address in the machine word.
#[derive(Clone, Copy, Default, kani::Arbitrary)]
struct Loader<const W: u64> {
    query: u64,
    cursor: u128,
    visits: u8,
    words: usize,
}

impl<const W: u64> Loader<W> {
    const SPAN: u128 = (W * (8 * W - 1)) as u128;

    fn slot(self, site: u64) -> Option<u32> {
        let distance = u128::from(site).wrapping_sub(self.cursor);
        (distance < Self::SPAN && distance % u128::from(W) == 0).then_some((distance / u128::from(W)) as u32)
    }

    fn push(&mut self, word: u64) {
        assert!(word != 1 && (W == 8 || word <= u64::from(u32::MAX)));
        let hit = if word & 1 == 0 {
            self.cursor = u128::from(word) + u128::from(W);
            self.query == word
        } else {
            assert!(self.words != 0);
            let found = self.slot(self.query).is_some_and(|i| (word >> (i + 1)) & 1 != 0);
            self.cursor += Self::SPAN;
            found
        };
        self.visits += u8::from(hit);
        self.words += 1;
    }

    // At most one visit is still owed. If so, its exact slot is marked
    // in the unflushed window. A committed visit is behind the cursor.
    fn matches(self, p: Prefix, at: usize, mask: u64) -> bool {
        let q = self.query;
        let owed = self.slot(q).is_some_and(|i| mask >> i & 1 != 0);
        self.words <= at
            && (self.words == 0) == (at == 0)
            && (at != 0 || (self.cursor == 0 && !p.seen && mask == 0))
            && literal_word::<W>(p.last)
            && self.cursor & 1 == 0
            && self.cursor <= u128::from(p.last) + Self::SPAN
            && (at == 0 || if mask == 0 { u128::from(p.last) < self.cursor } else { self.slot(p.last).is_some() })
            && mask >> (8 * W - 1) == 0
            && (self.visits == 0 || u128::from(q) < self.cursor)
            && u16::from(p.seen) == u16::from(self.visits) + u16::from(owed)
            && (!p.seen || q <= p.last)
            && (at == 0 || p.last != q || p.seen)
    }
}

// The live cells at an arbitrary induction boundary. A sorted suffix
// can supply any next one or two sites consistent with its predecessor.
// The loop heads inspect the same absolute indices as the slice cursor.
#[derive(Clone, Copy, Default, kani::Arbitrary)]
struct Sites<const W: u64> {
    len: usize,
    start: usize,
    at: usize,
    literal: u64,
    a: u64,
    b: u64,
    mask: u64,
    prefix: Prefix,
    before: Loader<W>,
    entered: bool,
    reads: usize,
}

impl<const W: u64> std::ops::Index<usize> for Sites<W> {
    type Output = u64;

    fn index(&self, i: usize) -> &u64 {
        assert!(i == self.start && i < self.len);
        &self.literal
    }
}

impl<const W: u64> Input for Sites<W> {
    fn len(self) -> usize {
        self.len
    }
}

impl<const W: u64> Scan for Sites<W> {
    fn read(&mut self, i: usize) -> Option<u64> {
        assert!(self.entered && self.reads < 2 && i == self.at + self.reads && i <= self.len);
        self.reads += 1;
        (i < self.len).then_some(if i == self.at { self.a } else { self.b })
    }

    fn duplicate_head(&mut self, next: &mut usize) {
        if self.entered {
            assert!(self.reads == 1 && self.a == self.literal && *next == self.at + 1 && *next <= self.len);
            kani::cover!(*next - self.start > 65535, "long duplicate run");
            kani::assume(false);
        }
        assert!(*next == self.start + 1);
        *next = self.at;
        self.entered = true;
    }

    fn pair_head<const N: u64>(&mut self, next: &mut usize, w: &mut Window<N>) {
        assert!(W == N && w.cursor.get() == self.before.cursor as u64);
        if self.entered {
            assert!(self.reads == 2 && *next == self.at + 2 && *next <= self.len);
            assert!(self.before.slot(self.a).is_some() && self.before.slot(self.b).is_some());
            let q = self.before.query;
            let p = self.prefix.accept(self.a, q).accept(self.b, q);
            assert!(w.bitmap.0 != 0 && self.before.matches(p, *next, w.bitmap.0));
            kani::cover!(self.a == q && self.b == q && !self.prefix.seen, "duplicate pair owes one visit");
            kani::assume(false);
        }
        assert!(*next == self.start && w.bitmap.0 == 0);
        *next = self.at;
        w.bitmap.0 = self.mask;
        self.entered = true;
    }
}

struct Proof {
    total: usize,
    query: u64,
    run: Option<usize>,
    in_window: bool,
}

impl Proof {
    // On return from fill, zero or one sites in the final pair fit.
    // The first site that fails must survive to the next scan.
    fn finish<const W: u64>(&self, input: &Cursor<Sites<W>>, out: Loader<W>, emitted: bool) {
        let s = input.sites;
        let first = s.at < self.total && s.before.slot(s.a).is_some();
        let end = s.at + usize::from(first);
        assert!(input.index == end && end <= self.total);
        let p = if first { s.prefix.accept(s.a, self.query) } else { s.prefix };
        if end < self.total {
            let held = if first { s.b } else { s.a };
            assert!(held > p.last && s.before.slot(held).is_none());
        }
        assert!(emitted == (end > s.start));
        assert!(out.words == s.before.words + usize::from(emitted));
        assert!(out.cursor == s.before.cursor + if emitted { Loader::<W>::SPAN } else { 0 });
        assert!(out.visits == u8::from(p.seen));
        assert!(out.matches(p, end, 0));
        kani::cover!(first && end < self.total && s.b == self.query && !p.seen, "held query stays unseen");
        kani::cover!(emitted && out.visits == 1 && end == self.total && end > 65535, "late final hit");
    }

    fn outer<const W: u64>(&mut self, input: &mut Cursor<Sites<W>>, out: &mut Loader<W>) -> bool {
        if let Some(start) = self.run {
            self.finish(input, *out, false);
            assert!(input.index > start);
            kani::cover!(input.index < self.total, "return to a literal");
            return true;
        }
        assert!(input.index == 0 && out.matches(Prefix::default(), 0, 0));
        let s = &mut input.sites;
        s.start = kani::any();
        s.prefix = kani::any();
        *out = kani::any();
        kani::assume(s.start <= self.total && out.query == self.query && out.matches(s.prefix, s.start, 0));
        s.before = *out;
        input.index = s.start;
        self.run = Some(s.start);
        if s.start < self.total {
            (s.literal, s.at, s.a) = kani::any();
            kani::assume(literal_word::<W>(s.literal) && (s.start == 0 || s.literal > s.prefix.last));
            kani::assume(s.start < s.at && s.at <= self.total);
            kani::assume(s.at == self.total || (literal_word::<W>(s.a) && s.a >= s.literal));
        }
        false
    }

    fn inner<const W: u64>(&mut self, input: &mut Cursor<Sites<W>>, out: &mut Loader<W>, w: &mut Window<W>) -> bool {
        assert!(w.cursor.get() == out.cursor as u64 && w.bitmap.0 == 0);
        if self.in_window {
            self.finish(input, *out, true);
            return true;
        }
        let s = &mut input.sites;
        assert!(input.index == s.at && (s.at == self.total || s.a > s.literal));
        assert!(out.words == s.before.words + 1 && out.cursor == u128::from(s.literal) + u128::from(W));
        let p = s.prefix.accept(s.literal, self.query);
        assert!(out.visits == u8::from(p.seen));
        assert!(out.matches(p, s.at, 0));
        kani::cover!(out.cursor >= 1u128 << (8 * W) && p.seen, "wrap after the final literal");

        // Generalize at both the window and pair boundaries. With no
        // accepted pair the committed prefix is the initial case. With
        // pairs pending the back edge proves preservation of matches.
        self.in_window = true;
        *out = kani::any();
        (s.start, s.at, s.mask, s.prefix, s.a, s.b) = kani::any();
        kani::assume(self.run.unwrap() < s.start && s.start <= s.at && s.at <= self.total);
        kani::assume((s.at - s.start) % 2 == 0 && (s.at == s.start) == (s.mask == 0));
        kani::assume(out.query == self.query && out.words <= s.start && out.matches(s.prefix, s.at, s.mask));
        kani::assume(literal_word::<W>(s.a) && literal_word::<W>(s.b) && s.b >= s.a);
        kani::assume(s.at == self.total || (s.a >= s.prefix.last && (s.mask != 0 || s.a > s.prefix.last)));
        s.before = *out;
        input.index = s.start;
        *w = Window::new(EvenAddress(out.cursor as u64));
        false
    }
}

fn encode_and_load<const W: u64>() {
    let (total, query): (usize, u64) = kani::any();
    kani::assume(total <= isize::MAX as usize / 8);
    let mut input = Cursor::new(Sites { len: total, ..Sites::<W>::default() });
    let mut out = Loader { query, ..Loader::<W>::default() };
    let mut proof = Proof { total, query, run: None, in_window: false };
    encode_runs!(input, out, W, proof);
    assert!(input.index == total && out.words <= total);
    assert!(out.visits == u8::from(input.sites.prefix.seen));
    kani::cover!(total == 0 && out.words == 0 && out.visits == 0, "empty table");
    kani::cover!(total > 65535 && out.visits == 0 && query < input.sites.prefix.last, "miss inside the range");
}

#[kani::proof]
#[kani::unwind(3)]
fn elf32_encoder_pushes_visit_each_input_site_once() {
    encode_and_load::<4>();
}

#[kani::proof]
#[kani::unwind(3)]
fn elf64_encoder_pushes_visit_each_input_site_once() {
    encode_and_load::<8>();
}
