#[kani::proof]
#[kani::unwind(5)]
fn scatter_is_a_stable_bijection() {
    let keys = kani::any::<[u8; 4]>().map(|c| c & 3);
    let categories = keys.map(|c| CATEGORIES[usize::from(c)]);
    let mut counts = [[0; 4]; 2];
    for i in 0..4 {
        counts[i / 2][categories[i] as usize] += 1;
    }
    let starts = super::chunk_starts(&counts);
    assert_eq!(starts.len(), 2);
    let mut mask = 0u8;
    let ids = [0usize, 1, 2, 3];
    for c in 0..2 {
        let r = c * 2..c * 2 + 2;
        super::scatter(&ids[r.clone()], &categories[r], starts[c], |slot, &i| {
            let mut rank = 0;
            for j in 0..4 {
                rank += usize::from((keys[j], j) < (keys[i], i));
            }
            assert_eq!(slot, rank);
            assert!(slot < 4);
            let bit = 1 << slot;
            assert_eq!(mask & bit, 0);
            mask |= bit;
        });
    }
    assert_eq!(mask, 15);
    kani::cover!(keys == [3, 0, 0, 3], "ties across chunks");
}

// Run the production partition against a sequential scheduler. A slot
// has a single writer iff the per-chunk writes commute. Assert that
// property before publication, independently of the final byte check.
use self as bald_par;
use self as bald_parallel_write;
use super::{CATEGORIES, Category, chunk_starts, scatter};
use std::cell::Cell;

const CHUNK: usize = 2;
struct Par(Cell<bool>);
impl Par {
    fn iter<'a, T>(&self, values: &'a [T]) -> std::slice::Iter<'a, T> {
        values.iter()
    }
    fn windows<'a, T>(&self, values: &'a [T], n: usize) -> std::slice::Windows<'a, T> {
        values.windows(n)
    }
    fn chunks<'a, T>(&self, values: &'a [T], n: usize) -> std::slice::Chunks<'a, T> {
        self.0.set(true);
        values.chunks(n)
    }
    fn chunks_mut<'a, T>(&self, values: &'a mut [T], n: usize) -> std::slice::ChunksMut<'a, T> {
        values.chunks_mut(n)
    }
}

trait MinLen: Sized {
    fn with_min_len(self, _: usize) -> Self {
        self
    }
}
impl<T> MinLen for std::slice::Iter<'_, T> {}

// Three or four input records always form two chunks. Collect into
// fixed slots so CBMC needn't model symbolic writes to nested count
// arrays. Check both lengths and hide padding from the partition.
struct Bounded<T>([T; 4], usize);
impl FromIterator<Category> for Bounded<Category> {
    fn from_iter<I: IntoIterator<Item = Category>>(source: I) -> Self {
        let mut items = source.into_iter();
        let a = items.next().unwrap();
        let b = items.next().unwrap();
        let c = items.next().unwrap();
        let Some(d) = items.next() else {
            return Self([a, b, c, a], 3);
        };
        assert!(items.next().is_none());
        Self([a, b, c, d], 4)
    }
}
impl FromIterator<[usize; 4]> for Bounded<[usize; 4]> {
    fn from_iter<I: IntoIterator<Item = [usize; 4]>>(source: I) -> Self {
        let mut items = source.into_iter();
        let first = items.next().unwrap();
        let last = items.next().unwrap();
        assert!(items.next().is_none());
        Self([first, last, first, first], 2)
    }
}
impl<T> std::ops::Deref for Bounded<T> {
    type Target = [T];
    fn deref(&self) -> &Self::Target {
        &self.0[..self.1]
    }
}

struct UninitVec<T>([Cell<Option<T>>; 4], usize);
impl<T: Copy> UninitVec<T> {
    fn new(n: usize) -> Self {
        assert!(n == 3 || n == 4);
        Self([const { Cell::new(None) }; 4], n)
    }
    fn writer(&mut self) -> &Self {
        self
    }
    unsafe fn write(&self, index: usize, value: T) {
        assert!(index < self.1 && self.0[index].replace(Some(value)).is_none());
    }
}

// Keep both byte buffers flat. CBMC's memcpy on nested array objects
// can update just their first inner array for a multi-record chunk.
struct Published<const N: usize>([u8; 8], usize);
impl<const N: usize> std::ops::Deref for Published<N> {
    type Target = [[u8; N]];
    fn deref(&self) -> &Self::Target {
        &self.0.as_chunks::<N>().0[..self.1]
    }
}
impl<const N: usize> UninitVec<[u8; N]> {
    unsafe fn assume_init(self) -> Published<N> {
        assert!(N == 2);
        let mut bytes = [0u8; 8];
        for i in 0..self.1 {
            let row = self.0[i].get().unwrap();
            bytes[2 * i] = row[0];
            bytes[2 * i + 1] = row[1];
        }
        Published(bytes, self.1)
    }
}

#[allow(unused_imports, reason = "the sequential scheduler uses standard iterators")]
mod partition_check {
    use super::{
        Bounded as Vec, CATEGORIES, CHUNK, Category, MinLen, bald_par, bald_parallel_write, chunk_starts, scatter,
    };
    include!("partition.rs");

    fn check<const N: usize>() {
        let keys = kani::any::<[u8; 4]>().map(|k| k & 3);
        let n = N;
        let mut bytes = [keys[0], 0, keys[1], 1, keys[2], 2, keys[3], 3];
        let records = bytes.as_chunks_mut::<2>().0;
        let scheduler = super::Par(std::cell::Cell::new(false));
        partition(&scheduler, &mut records[..n], |record| CATEGORIES[usize::from(record[0])]);
        let sorted = keys[0] <= keys[1] && keys[1] <= keys[2] && (n == 3 || keys[2] <= keys[3]);
        // Original positions are unique. A permutation preserving each
        // payload and strictly increasing (category, position) pairs is
        // exactly the stable sort, including ties across chunk boundaries.
        let mut seen = 0u8;
        for k in 0..n {
            let [category, id] = records[k];
            assert!(usize::from(id) < n);
            assert!(seen & (1 << id) == 0);
            seen |= 1 << id;
            assert!(category == keys[usize::from(id)]);
            if k != 0 {
                let [prior, position] = records[k - 1];
                assert!(prior < category || (prior == category && position < id));
            }
        }
        assert!(seen == (1u8 << n) - 1);
        assert!(scheduler.0.get() != sorted);
        if n == 3 {
            assert!(records[3][0] == keys[3] && records[3][1] == 3);
        }
        kani::cover!(sorted, "sorted bypass");
        kani::cover!(keys[0] == 3 && keys[1] == 0 && keys[2] == 0, "tie across chunks with empty classes");
    }

    #[kani::proof]
    #[kani::unwind(5)]
    fn short_tail_preserves_order_and_neighbor() {
        check::<3>();
    }

    #[kani::proof]
    #[kani::unwind(5)]
    fn counts_drive_stable_publication() {
        check::<4>();
    }
}
