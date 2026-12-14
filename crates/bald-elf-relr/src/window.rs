use super::sites::SortedSites;
use std::num::NonZeroU64;

// Even sites need not be word aligned. Only literals need a parity check:
// every accepted slot is a whole number of words from an even cursor.
#[repr(transparent)]
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) struct EvenAddress(u64);

impl EvenAddress {
    #[inline(always)]
    fn literal(base: u64) -> Self {
        assert_eq!(base & 1, 0, "RELR address {base:#x} is odd");
        Self(base)
    }

    #[inline(always)]
    pub(super) fn get(self) -> u64 {
        self.0
    }

    #[inline(always)]
    fn advance<const WORD: u64>(self, words: u64) -> Self {
        const {
            assert!(WORD == 4 || WORD == 8);
        };
        Self(self.0.wrapping_add(words * WORD))
    }
}

// Untagged payload. The only way to set a bit checks the slot against
// the same width that determines how far a flush advances the cursor.
#[repr(transparent)]
#[derive(Clone, Copy)]
struct Bitmap<const WORD: u64>(u64);

impl<const WORD: u64> Bitmap<WORD> {
    const SLOTS: u64 = WORD * 8 - 1;

    #[inline(always)]
    fn insert(&mut self, cursor: EvenAddress, address: u64) -> bool {
        // Rotate the byte distance into a slot index. Misalignment moves
        // a low bit to the top, so one comparison rejects both gaps and
        // changes of residue. A site below the cursor wraps to a large
        // distance because it follows the previous site in sorted order.
        let bit = address.wrapping_sub(cursor.get()).rotate_right(WORD.trailing_zeros());
        if bit >= Self::SLOTS {
            return false;
        }
        self.0 |= 1u64 << bit;
        true
    }

    #[inline(always)]
    fn pending(self) -> Option<Pending<WORD>> {
        NonZeroU64::new(self.0).map(Pending)
    }
}

// Only nonempty payloads can advance the window or become encoded words.
// The all-zero payload is reserved for padding at emission time.
#[repr(transparent)]
struct Pending<const WORD: u64>(NonZeroU64);

impl<const WORD: u64> Pending<WORD> {
    #[inline(always)]
    fn word(self) -> u64 {
        (self.0.get() << 1) | 1
    }
}

// The input slice and position travel together. The encoder cannot
// advance independently of the site it actually inspected.
pub(super) struct Cursor<'a> {
    sites: SortedSites<'a>,
    index: usize,
}

impl<'a> Cursor<'a> {
    #[inline(always)]
    pub(super) fn new(sites: SortedSites<'a>) -> Self {
        Self { sites, index: 0 }
    }

    #[inline(always)]
    pub(super) fn literal<const WORD: u64>(&mut self) -> Option<(EvenAddress, Window<WORD>)> {
        if self.index >= self.sites.addresses().len() {
            return None;
        }
        let (base, next, window) = Window::literal(self.sites, self.index);
        self.index = next;
        Some((base, window))
    }

    #[inline(always)]
    pub(super) fn fill<const WORD: u64>(&mut self, window: &mut Window<WORD>) {
        let addrs = self.sites.addresses();
        // Both attempts stop independently at a gap, residue change
        // or EOF. A refused site stays at the front of the input.
        while let Some(&address) = addrs.get(self.index) {
            if !window.insert(address, &mut self.index) {
                break;
            }
            let Some(&next) = addrs.get(self.index) else { break };
            if !window.insert(next, &mut self.index) {
                break;
            }
        }
    }
}

// The cursor is the first bitmap slot, modulo 2^64. If it wraps after
// a literal or bitmap, the remaining sorted sites are all near u64::MAX.
// Their distance from the wrapped cursor is too large for another slot.
pub(super) struct Window<const WORD: u64> {
    cursor: EvenAddress,
    bitmap: Bitmap<WORD>,
}

// One step over the literal's equal run, at any input position.
#[inline(always)]
fn after_duplicate(base: u64, candidate: Option<&u64>, at: usize) -> Option<usize> {
    (candidate == Some(&base)).then(|| at + 1)
}

impl<const WORD: u64> Window<WORD> {
    #[inline(always)]
    fn new(cursor: EvenAddress) -> Self {
        Self { cursor, bitmap: Bitmap(0) }
    }

    #[inline(always)]
    fn literal(sites: SortedSites<'_>, i: usize) -> (EvenAddress, usize, Self) {
        let addrs = sites.addresses();
        let base = addrs[i];
        let base = EvenAddress::literal(base);
        // Repeated literals precede the first slot. Later repeats land
        // on a bit already set and are consumed by insert.
        let mut next = i + 1;
        while let Some(after) = after_duplicate(base.get(), addrs.get(next), next) {
            next = after;
        }
        (base, next, Self::new(base.advance::<WORD>(1)))
    }

    #[inline(always)]
    fn insert(&mut self, address: u64, index: &mut usize) -> bool {
        if !self.bitmap.insert(self.cursor, address) {
            return false;
        }
        *index += 1;
        true
    }

    #[inline(always)]
    pub(super) fn flush(&mut self) -> Option<u64> {
        let entry = self.bitmap.pending()?.word();
        *self = Self::new(self.cursor.advance::<WORD>(Bitmap::<WORD>::SLOTS));
        Some(entry)
    }
}

#[cfg(kani)]
mod induction;

#[cfg(all(kani, test))]
mod history;

#[cfg(kani)]
impl<const W: u64> super::Encoding<W> {
    pub fn literal(site: u64) -> (u64, Self) {
        let input = [site];
        let mut sites = Cursor::new(SortedSites::singleton(&input));
        let (address, window) = sites.literal::<W>().unwrap();
        assert!(sites.index == 1);
        (address.get(), Self { cursor: window.cursor.get(), mask: window.bitmap.0 })
    }

    pub fn duplicate(previous: u64, site: u64) -> bool {
        after_duplicate(previous, Some(&site), 0).is_some()
    }

    pub fn insert(&mut self, site: u64) -> bool {
        let mut w = Window { cursor: EvenAddress(self.cursor), bitmap: Bitmap::<W>(self.mask) };
        let mut index = 0;
        let accepted = w.insert(site, &mut index);
        assert!(index == usize::from(accepted) && w.cursor.get() == self.cursor);
        self.mask = w.bitmap.0;
        accepted
    }

    pub fn flush(&mut self) -> Option<u64> {
        let mut w = Window { cursor: EvenAddress(self.cursor), bitmap: Bitmap::<W>(self.mask) };
        let word = w.flush();
        self.cursor = w.cursor.get();
        self.mask = w.bitmap.0;
        word
    }
}
