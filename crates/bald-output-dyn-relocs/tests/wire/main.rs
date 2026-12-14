//! An arbitrary sorted site stream observed at one address. One transition
//! consumes a site, emits a word, or does both. A refusal which emitted a
//! bitmap leaves its input at the front of the next transition.
#![cfg(kani)]
#![feature(allocator_api, vec_push_within_capacity)]

use bald_elf_relr::Encoding;
use bald_elf_replace_relr::observation;
use bald_output_dyn_relocs::emit_observed;

const CURSOR_LIMIT: u128 = (1u128 << 64) + 504;

#[derive(Default, kani::Arbitrary)]
struct Stream {
    // Mathematical loader cursor and the encoder's not-yet-emitted bits.
    base: u128,
    mask: u64,
    last: u64,
    held: u64,
    retry: u8,
    sealed: u8,
    consumed: usize,
    words: usize,
    padding: usize,
    // Count loader visits independently of the input membership flag.
    visits: u8,
    seen: u8,
    rejected: u8,
}

// The output pass swaps canonical little-endian words for BE targets.
// Recover the word by positional weights, independently of the writer.
fn load<const W: u64>(bytes: [u8; 8], big: bool) -> u64 {
    let mut wire = bytes;
    if big {
        bald_elf_byteorder::flip_observed(&mut wire, W);
    }
    let mut word = 0;
    for i in 0..W {
        let shift = if big { W - 1 - i } else { i };
        word |= u64::from(wire[i as usize]) << (8 * shift);
    }
    word
}

impl Stream {
    fn emit<const W: u64>(&mut self, word: Option<u64>, query: u64, big: bool) {
        assert!(self.words < isize::MAX as usize / W as usize);
        let bytes = emit_observed(W as usize, self.words, word);
        let raw = load::<W>(bytes, big);
        assert!(raw == word.unwrap_or(1));
        let direct = raw & 1 == 0;
        let origin = if direct { u128::from(raw) } else { self.base };
        let bits = if direct { 1 } else { raw >> 1 };
        let end = origin + u128::from(if direct { W } else { (W * 8 - 1) * W });
        let delta = u128::from(query).wrapping_sub(origin);
        let slot = delta / u128::from(W);
        let mut visit = delta % u128::from(W) == 0 && slot < 64 && (bits >> slot) & 1 == 1;
        if W == 8 && !big && self.rejected == 0 {
            let prior = (self.words > 0).then_some(self.base as u64);
            let decoded = observation::read(prior, bytes, query);
            let fits = (direct || self.words > 0) && end <= u128::from(u64::MAX);
            assert!(decoded.is_some() == fits);
            if let Some((base, flags, next, found)) = decoded {
                assert!(u128::from(base) == origin && flags == bits && u128::from(next) == end);
                assert!(found == visit);
                visit = found;
            } else {
                self.rejected = 1;
            }
        }
        self.visits += u8::from(visit);
        // A data word advances by at most 504 bytes from an in-range
        // address. Only trailing padding can pass this even sentinel.
        // It names no sites and cannot revive a rejected read.
        self.base = end.min(CURSOR_LIMIT);
        self.words += 1;
    }

    fn flush<const W: u64>(&mut self, mut enc: Encoding<W>, query: u64, big: bool) {
        let word = enc.flush().unwrap();
        assert!(word & 1 == 1 && enc.mask == 0);
        self.emit::<W>(Some(word), query, big);
        assert!(enc.cursor == self.base as u64);
        self.mask = enc.mask;
    }

    fn step<const W: u64>(&mut self, query: u64, big: bool, next: Option<u64>) {
        if self.sealed == 1 {
            // The reserved output must fit a Rust slice.
            kani::assume(self.words < isize::MAX as usize / W as usize);
            self.emit::<W>(None, query, big);
            self.padding += 1;
            return;
        }
        let mut enc = Encoding::<W> { cursor: self.base as u64, mask: self.mask };
        if self.retry == 0 && next.is_none() {
            if self.mask != 0 {
                self.flush(enc, query, big);
            } else {
                assert!(enc.flush().is_none());
            }
            self.sealed = 1;
            return;
        }

        let site = if self.retry == 1 {
            self.held
        } else {
            kani::assume(self.consumed < isize::MAX as usize / 8);
            let site = next.unwrap();
            kani::assume(site >= self.last && site & 1 == 0 && (W == 8 || site <= u64::from(u32::MAX)));
            site
        };
        if self.words != 0 && self.mask == 0 && Encoding::<W>::duplicate(self.last, site, self.consumed) {
            assert!(site == self.last);
        } else if self.words != 0 && enc.insert(site, self.consumed) {
            self.mask = enc.mask;
        } else if self.mask != 0 {
            assert!(enc.mask == self.mask && self.retry == 0);
            self.flush(enc, query, big);
            self.held = site;
            self.retry = 1;
            return;
        } else {
            assert!(enc.flush().is_none());
            let (literal, opened) = Encoding::<W>::literal(site);
            self.emit::<W>(Some(literal), query, big);
            assert!(opened.cursor == self.base as u64 && opened.mask == 0);
        }
        self.retry = 0;
        self.consumed += 1;
        self.last = site;
        self.seen |= u8::from(site == query);
    }
}

fn invariant<const W: u64>(s: &Stream, query: u64, big: bool) -> bool {
    let max = if W == 4 { u64::from(u32::MAX) } else { u64::MAX };
    let slots = W * 8 - 1;
    let stride = W as u128;
    let span = slots as u128 * stride;
    let q = query as u128;
    // Every pending nonempty bitmap has already consumed at least one
    // site beyond the number of words emitted. Padding consumes none.
    s.words <= isize::MAX as usize / W as usize
        && s.consumed <= isize::MAX as usize / 8
        && (s.retry == 0 || s.consumed < isize::MAX as usize / 8)
        && s.padding <= s.words
        && s.sealed <= 1
        && s.rejected <= 1
        && (s.rejected == 0 || (W == 8 && !big && s.words != 0))
        && s.retry <= 1
        && s.words - s.padding + usize::from(s.mask != 0) <= s.consumed
        && ((s.words == s.padding) == (s.consumed == 0))
        && (s.sealed == 1 || s.padding == 0)
        && (s.retry == 0 || (s.sealed == 0 && s.mask == 0 && s.held >= s.last && s.held <= max && s.held & 1 == 0))
        && s.last <= max
        && s.last & 1 == 0
        && s.base & 1 == 0
        && (s.words != 0 || (s.base == 0 && s.last == 0 && s.mask == 0))
        && s.base <= CURSOR_LIMIT
        && (s.sealed == 1 || s.base <= s.last as u128 + span)
        && (W != 8 || big || s.rejected == 1 || s.base <= u64::MAX as u128)
        && s.mask >> slots == 0
        && (s.mask == 0
            || (s.sealed == 0
                && s.base <= s.last as u128
                && (s.last as u128) < s.base + span
                && s.last as u128 % stride == s.base % stride))
        && (s.words == 0 || s.mask != 0 || (s.last as u128) < s.base)
        && s.seen <= 1
        && s.visits <= s.seen
        && (s.seen == 0 || (s.words > s.padding && query <= s.last))
        && (s.words == s.padding || query != s.last || s.seen == 1)
        && (s.visits == 0 || q < s.base)
        && ((s.seen != s.visits)
            == (q >= s.base
                && q < s.base + span
                && q % stride == s.base % stride
                && (s.mask >> (((q - s.base) / stride) & 63)) & 1 == 1))
}

// Base, arbitrary inductive step, and observation at end of input.
// The unwind bound is for one word and the singleton literal scan.
fn stream<const W: u64>() -> Stream {
    let (query, big): (u64, bool) = kani::any();
    kani::assume(W == 8 || query <= u64::from(u32::MAX));
    assert!(invariant::<W>(&Stream::default(), query, big));
    let mut s: Stream = kani::any();
    kani::assume(invariant::<W>(&s, query, big));
    if s.sealed == 1 {
        assert!(s.seen == s.visits);
        assert!(s.words - s.padding <= s.consumed);
    }
    s.step::<W>(query, big, kani::any());
    assert!(invariant::<W>(&s, query, big));
    kani::cover!(s.words > 65535 && s.sealed == 1 && s.visits == 1, "long table hits");
    kani::cover!(s.padding > 1 && s.visits == 0 && s.words > s.padding, "padded table misses");
    kani::cover!(s.retry == 1 && s.held == query, "refused site survives a flush");
    s
}

#[kani::proof]
#[kani::unwind(10)]
fn elf64_stream_visits_exactly_the_input_sites() {
    let s = stream::<8>();
    kani::cover!(s.rejected == 1 && s.base > u128::from(u64::MAX) && s.visits == 1, "cursor overflow after a hit");
}

#[kani::proof]
#[kani::unwind(10)]
fn elf32_stream_visits_exactly_the_input_sites() {
    stream::<4>();
}

mod history;
mod ranks;
