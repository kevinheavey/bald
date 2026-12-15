// Only the name hash is consumed by construction.
#[derive(Clone, Copy)]
struct Global {
    hash: u64,
}
use super::SortedIndex;
use std::cell::OnceCell;

struct Lookup {
    globals: [Vec<Global>; 3],
    index: OnceCell<SortedIndex<std::vec::Vec<(u64, u32, u32)>>>,
}

mod bald_par {
    pub(crate) struct Par {
        pub hash: u64,
        pub other: u64,
        pub observed: std::cell::Cell<bool>,
    }
    // Expand the three indexed tasks directly. This avoids presenting
    // the solver with a symbolic selection between borrowed output regions.
    pub(super) struct Jobs<T>([T; 3]);
    pub(super) struct Paired<T>([T; 3]);
    pub(super) struct Enumerated<T>([T; 3]);
    impl<T> Jobs<T> {
        pub(super) fn zip<U>(self, [x, y, z]: &[U; 3]) -> Paired<(T, &U)> {
            let [a, b, c] = self.0;
            Paired([(a, x), (b, y), (c, z)])
        }
    }
    impl<T> Paired<T> {
        pub(super) fn enumerate(self) -> Enumerated<T> {
            Enumerated(self.0)
        }
    }
    impl<T> Enumerated<T> {
        pub(super) fn for_each(self, work: impl Fn((usize, T))) {
            let [a, b, c] = self.0;
            work((0, a));
            work((1, b));
            work((2, c));
        }
    }
    impl Par {
        pub fn iter<'a, T>(&self, input: &'a [T; 3]) -> &'a [T; 3] {
            input
        }
        pub(super) fn into_iter<T>(&self, input: super::Vec<T>) -> Jobs<T> {
            let super::Vec::Three(items) = input else { panic!("missing table plan") };
            Jobs(items)
        }
        pub fn sort_unstable(&self, index: &mut [(u64, u32, u32)]) {
            // Observe all rows before the library sort can move them.
            assert!(index.len() == 3);
            let (h0, t0, r0) = index[0];
            let (h1, t1, r1) = index[1];
            let (h2, t2, r2) = index[2];
            assert!(h0 == self.hash && t0 == 0 && r0 == 0);
            assert!(h1 == self.other && t1 == 0 && r1 == 1);
            assert!(h2 == self.hash && t2 == 2 && r2 == 0);
            self.observed.set(true);
        }
    }
}

// Stop at publication. sorted_hash_lookup_preserves_each_collision
// separately checks the query over arbitrarily sorted hashes.
fn matching(_: &SortedIndex<std::vec::Vec<(u64, u32, u32)>>, _: u64) -> std::iter::Empty<(usize, usize)> {
    std::iter::empty()
}
include!("named.rs");

// Store just the three source tables and work items inline. The
// published index stays a real Vec in the production OnceCell.
enum Vec<T> {
    Empty,
    One([T; 1]),
    Two([T; 2]),
    Three([T; 3]),
}
impl<T> Vec<T> {
    fn with_capacity(n: usize) -> Self {
        assert!(n == 3);
        Self::Empty
    }
    fn len(&self) -> usize {
        self[..].len()
    }
    fn push(&mut self, item: T) {
        *self = match std::mem::replace(self, Self::Empty) {
            Self::Empty => Self::One([item]),
            Self::One([a]) => Self::Two([a, item]),
            Self::Two([a, b]) => Self::Three([a, b, item]),
            Self::Three(_) => panic!("fourth table plan"),
        };
    }
}
impl<T> std::ops::Deref for Vec<T> {
    type Target = [T];
    fn deref(&self) -> &[T] {
        match self {
            Self::Empty => &[],
            Self::One(a) => a,
            Self::Two(a) => a,
            Self::Three(a) => a,
        }
    }
}
impl<'a, T> IntoIterator for &'a Vec<T> {
    type Item = &'a T;
    type IntoIter = std::slice::Iter<'a, T>;
    fn into_iter(self) -> Self::IntoIter {
        self.iter()
    }
}
#[kani::proof]
#[kani::unwind(4)]
fn every_index_row_has_its_own_table_and_ordinal() {
    let hash = kani::any::<u64>();
    let other = kani::any::<u64>();
    let globals = [Vec::Two([Global { hash }, Global { hash: other }]), Vec::Empty, Vec::One([Global { hash }])];
    let lookup = Lookup { globals, index: OnceCell::new() };
    let par = bald_par::Par { hash, other, observed: std::cell::Cell::new(false) };
    let _rows = lookup.named(&par, hash);
    assert!(par.observed.get());
    assert!(lookup.index.get().unwrap().0.len() == 3);
    kani::cover!(hash == other && hash == 0, "all hashes collide across a gap");
    kani::cover!(hash == u64::MAX && other == u64::from(u32::MAX), "distinct hashes despite matching low halves");
}
