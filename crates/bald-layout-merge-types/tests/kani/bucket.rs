// Scale the byte stride and block length to two. Keep the split and fill
// arithmetic. Initialize the model to an impossible fragment index so even
// a missing assignment of a zero bound is observable.
use super::MergeFrag;
const FRAG_BUCKET_SHIFT: u32 = 1;
const BLOCK_BUCKETS: usize = 2;
const RANGE: usize = 1;
include!("../../src/bounds.rs");

mod std {
    pub mod thread {
        pub struct Scope;
        pub fn scope(f: impl FnOnce(&Scope)) {
            f(&Scope);
        }
        impl Scope {
            pub fn spawn(&self, f: impl FnOnce()) {
                f();
            }
        }
    }
}
struct RadixWorkers(usize);
impl RadixWorkers {
    fn reserve(n: usize) -> Self {
        assert!(n == 5);
        // Either a 4+1 split or a 2+2+1 split of the five buckets.
        Self(if kani::any() { 1 } else { 2 })
    }
}
struct Vec<T> {
    slots: [T; 5],
    n: usize,
}
impl<T> Vec<T> {
    fn as_mut_slice(&mut self) -> &mut [T] {
        &mut self.slots[..self.n]
    }
    fn as_slice(self) -> Self {
        self
    }
}
macro_rules! vec {
    (0u16; $n:expr) => {
        Vec { slots: [u16::MAX; 5], n: $n }
    };
    (0u32; $n:expr) => {
        Vec { slots: [u32::MAX; 5], n: $n }
    };
}
struct Storage;
impl Storage {
    fn retain<T>(&self, x: T) -> T {
        x
    }
}
enum PreparedOffsetMap {
    Wide(Vec<u32>),
    Compact(Vec<u16>, Vec<u32>),
}
impl PreparedOffsetMap {
    fn wide(w: Vec<u32>) -> Self {
        Self::Wide(w)
    }
    fn compact(f: Vec<u16>, c: Vec<u32>) -> Self {
        Self::Compact(f, c)
    }
}
struct Builder {
    compact_bucket: bool,
}
impl Builder {
    fn build(&self, frags: &[MergeFrag]) -> PreparedOffsetMap {
        let last = frags.last().unwrap();
        let storage = Storage;
        include!("../../src/fill.rs")
    }
}
fn check<const COMPACT: bool>() {
    let x = kani::any_where(|x: &u32| (1..7).contains(x));
    let y = kani::any_where(|y: &u32| (x + 1..8).contains(y));
    let end = 8 + u32::from(kani::any::<bool>());
    let starts = [0, x, y, end];
    let frags = starts.map(|in_off| MergeFrag { in_off, out_off: 0, len: 1, owned: false, shard: 0 });
    let compact_bucket = COMPACT;
    let map = Builder { compact_bucket }.build(&frags);
    let b = usize::from(kani::any::<u8>() % 5);
    let bound = match map {
        PreparedOffsetMap::Compact(fine, coarse) => {
            assert!(compact_bucket && coarse.n == 3 && fine.n == 5);
            u32::from(fine.slots[b]) + coarse.slots[b / 2]
        }
        PreparedOffsetMap::Wide(wide) => {
            assert!(!compact_bucket && wide.n == 5);
            wide.slots[b]
        }
    };
    let mut expected = 0;
    for start in [x, y, end] {
        expected += u32::from(start <= 2 * b as u32);
    }
    assert!(bound == expected);
    kani::cover!(x == 1 && y == 2 && b == 3, "long empty gap");
    kani::cover!(b == 4 && end == 9, "last bucket begins before last fragment");
    kani::cover!(b == 4 && end == 8, "partial last block");
}

#[kani::proof]
#[kani::unwind(5)]
fn compact_bounds_match_every_fragment_search() {
    check::<true>();
}

#[kani::proof]
#[kani::unwind(5)]
fn wide_bounds_match_every_fragment_search() {
    check::<false>();
}
