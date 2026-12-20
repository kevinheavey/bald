//! Project a multiset onto its two partition points in sorted order.
//! The sort contract is a nondecreasing permutation. No claim here
//! depends on how the standard library selects or moves its pivots.
use super::Stream;

pub(super) const MAX_SITES: usize = isize::MAX as usize / 8;

#[derive(Default, Clone, Copy, PartialEq, Eq, kani::Arbitrary)]
pub(super) struct Ranks {
    below: usize,
    through: usize,
    pub len: usize,
}

impl Ranks {
    fn valid(self) -> bool {
        self.below <= self.through && self.through <= self.len && self.len <= MAX_SITES
    }

    pub fn push(&mut self, site: u64, query: u64) {
        self.below += usize::from(site < query);
        self.through += usize::from(site <= query);
        self.len += 1;
    }

    fn contains(self) -> bool {
        self.below < self.through
    }

    fn matches(self, i: usize, site: u64, query: u64) -> bool {
        (site < query) == (i < self.below) && (site <= query) == (i < self.through)
    }

    pub fn agrees(self, s: &Stream, query: u64, live: bool) -> bool {
        self.valid()
            && self.contains() == live
            && s.consumed <= self.len
            && (s.sealed == 0 || s.consumed == self.len)
            && (s.retry == 0 || (s.words != 0 && s.consumed < self.len && self.matches(s.consumed, s.held, query)))
            && (s.consumed == 0 || self.matches(s.consumed - 1, s.last, query))
            && (s.seen == 1) == (self.contains() && self.below < s.consumed)
    }

    // Generate a sorted slice lazily. The counts determine EOF and the
    // entire equal run. Values inside the two other runs remain arbitrary.
    pub fn next(self, index: usize, query: u64) -> Option<u64> {
        if index == self.len {
            return None;
        }
        if index < self.below {
            let site = kani::any();
            kani::assume(site < query);
            Some(site)
        } else if index < self.through {
            Some(query)
        } else {
            let site = kani::any();
            kani::assume(site > query);
            Some(site)
        }
    }
}
