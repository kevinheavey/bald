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

// Every permutation is a composition of adjacent exchanges. At an
// arbitrary cut, exchanging the next two elements preserves all counts.
// A common suffix then starts from identical states. Also run the real
// sorted-view constructor on the exchanged pair.
#[kani::proof]
#[kani::unwind(3)]
fn arbitrary_adjacent_exchange_preserves_the_two_partition_points() {
    let (a, b, query): (u64, u64, u64) = kani::any();
    let prefix: Ranks = kani::any();
    kani::assume(prefix.valid() && prefix.len <= MAX_SITES - 2);
    let append = |x, y| {
        let mut r = prefix;
        r.push(x, query);
        r.push(y, query);
        assert!(r.valid());
        r
    };
    let original = append(a, b);
    let exchanged = append(b, a);
    assert!(original == exchanged);
    let [first, last] = bald_elf_relr::sorted_pair([a, b]);
    assert!(first <= last);
    assert!(append(first, last) == original);
    assert!(original.contains() == (prefix.contains() || a == query || b == query));
    kani::cover!(prefix.len > 65535 && a > query && b == query, "late descending pair");
    kani::cover!(a == query && b == query && !prefix.contains(), "first two matches");
    kani::cover!(prefix.contains() && a < query && b > query, "old match survives");
}

// On a nondecreasing sequence these counts uniquely classify every
// index. Extending the sequence preserves the classification of an
// arbitrary earlier element and gives the new element its own class.
#[kani::proof]
fn sorted_prefix_classifies_every_input_position() {
    let (query, last, next): (u64, u64, u64) = kani::any();
    let mut rank: Ranks = kani::any();
    kani::assume(rank.valid() && rank.len < MAX_SITES);
    let n = rank.len;
    let (index, value): (usize, u64) = kani::any();
    if n == 0 {
        assert!(rank == Ranks::default() && !rank.contains());
    } else {
        kani::assume(last <= next && rank.matches(n - 1, last, query));
        kani::assume(index < n && rank.matches(index, value, query));
    }
    rank.push(next, query);
    assert!(rank.valid() && rank.len == n + 1);
    assert!(rank.matches(n, next, query));
    assert!(n == 0 || rank.matches(index, value, query));
    assert!(rank.next(rank.len, query).is_none());
    let probe: usize = kani::any();
    kani::assume(probe <= n);
    let site = rank.next(probe, query).unwrap();
    assert!(rank.matches(probe, site, query));
    kani::cover!(n == 0 && site == query, "singleton");
    kani::cover!(n > 65535 && probe == n && site > query && last == query, "first after equal run");
    kani::cover!(n + 1 == MAX_SITES && site < query, "last possible length");
}
