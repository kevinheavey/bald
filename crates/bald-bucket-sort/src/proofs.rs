use super::BucketId;
use std::iter::Iterator as IndexedParallelIterator;

// Ascending tokens and stable insertion must leave every individual range
// sorted. A call into the library sort is a proof failure for this fixture.
#[allow(dead_code, reason = "called through kani::stub")]
fn unexpected_sort<T: Ord>(_: &mut [T]) {
    unreachable!()
}

// The plan reserves all its slots up front. Verify every push fits
// without descending into the standard allocator's growth path.
#[allow(dead_code, reason = "called through kani::stub")]
fn reserved_push<T, A: std::alloc::Allocator>(rows: &mut std::vec::Vec<T, A>, value: T) {
    assert!(rows.push_within_capacity(value).is_ok());
}

// The extreme keys occupy adjacent buckets on either side of the high bit.
// Keep the scatter within allocated storage. Overfilling the last bucket
// instead triggers a checked bounds panic before the final cursor guard.
#[kani::proof]
#[kani::stub(<[u8]>::sort_unstable, unexpected_sort)]
#[kani::stub(std::vec::Vec::push, reserved_push)]
#[kani::unwind(5)]
fn serial_publication_requires_the_counted_histogram() {
    let counted = [false, true, false, true];
    let mask: u8 = kani::any();
    let placed = [1, 2, 4, 8].map(|bit| mask & bit != 0);
    let before = 2;
    let after = u8::from(placed[0]) + u8::from(placed[1]) + u8::from(placed[2]) + u8::from(placed[3]);
    kani::assume(after <= before);
    let calls = std::cell::Cell::new(0);
    let items = [0u8, 1, 2, 3];
    let output = super::serial_ranges(&items, &|&token| {
        let i = calls.get();
        calls.set(i + 1);
        let keys = if i < 8 { counted } else { placed };
        if keys[token as usize] { 1 << 63 } else { u64::MAX >> 1 }
    });
    assert!(calls.get() == 12);
    assert!(output.is_some() == (before == after));
    kani::cover!(before > after, "changed totals refused after scatter");
    kani::cover!(before == after && counted != placed, "permuted decisions with matching totals");
    kani::cover!(counted == placed, "stable callback");
    let Some(output) = output else { return };
    assert!(output.len() == items.len());
    let mut rank = 0;
    for bucket in [false, true] {
        for i in 0..4 {
            if placed[i] == bucket {
                assert!(output[rank] == items[i]);
                rank += 1;
            }
        }
    }
    assert!(rank == 4);
}

// Rayon preserves the indexed result of the counting pass. Complete the
// three paired scatter tasks in either direction, including an empty run.
struct Par {
    cut: usize,
    reverse: bool,
    replay: std::cell::Cell<bool>,
}

impl Par {
    fn chunks<'a, T>(&self, items: &'a [T], _: usize) -> std::array::IntoIter<&'a [T], 3> {
        let (a, b) = items.split_at(self.cut);
        if self.replay.replace(true) && self.reverse { [b, &[], a].into_iter() } else { [a, &[], b].into_iter() }
    }

    fn iter_mut<'a, T>(&self, rows: &'a mut [T]) -> std::array::IntoIter<&'a mut T, 3> {
        let [a, b, c] = rows else { panic!("expected three plans") };
        if self.reverse { [c, b, a].into_iter() } else { [a, b, c].into_iter() }
    }
}
mod rayon {
    pub fn current_num_threads() -> usize {
        1
    }
}

// The planning arrays have at most three entries: run plans, one row's
// saved IDs, bucket counters and prefix boundaries. Model these with an
// inline, checked buffer. The published vector stays std::vec::Vec.
struct Vec<T> {
    slots: [std::mem::MaybeUninit<T>; 3],
    len: usize,
    capacity: usize,
}

impl<T> Vec<T> {
    fn with_capacity(capacity: usize) -> Self {
        assert!(capacity <= 3);
        Self { slots: [const { std::mem::MaybeUninit::uninit() }; 3], len: 0, capacity }
    }
    fn push(&mut self, item: T) {
        assert!(self.len < self.capacity);
        self.slots[self.len].write(item);
        self.len += 1;
    }
}

impl<T> FromIterator<T> for Vec<T> {
    fn from_iter<I: IntoIterator<Item = T>>(items: I) -> Self {
        let mut result = Self::with_capacity(3);
        for item in items {
            result.push(item);
        }
        result
    }
}

impl<T> std::ops::Deref for Vec<T> {
    type Target = [T];
    fn deref(&self) -> &[T] {
        // SAFETY: push extends the prefix only after writing an entry.
        unsafe { std::slice::from_raw_parts(self.slots.as_ptr().cast(), self.len) }
    }
}
impl<T> std::ops::DerefMut for Vec<T> {
    fn deref_mut(&mut self) -> &mut [T] {
        // SAFETY: same initialized prefix, borrowed exclusively.
        unsafe { std::slice::from_raw_parts_mut(self.slots.as_mut_ptr().cast(), self.len) }
    }
}

macro_rules! vec {
    ($item:expr; $n:expr) => {
        Vec::from_iter(std::iter::repeat_n($item, $n))
    };
}

include!("scatter.rs");

#[kani::proof]
#[kani::unwind(6)]
fn published_scatter_matches_stable_bucket_ranks() {
    let cut = kani::any_where(|i: &usize| (1..4).contains(i));
    let reverse = kani::any();
    let par = Par { cut, reverse, replay: std::cell::Cell::new(false) };
    let mask: u8 = kani::any();
    let high = [1, 2, 4, 8].map(|bit| mask & bit != 0);
    let tokens = [0u8, 1, 2, 3];
    let (sorted, starts) = scatter(&par, &tokens, 2, |&i| u16::from(high[i as usize]));
    assert!(starts.len() == 3 && starts[0] == 0 && starts[2] == 4);
    assert!(sorted.len() == 4);
    // Serial reference order visits the low bucket before the high one.
    // Every token must occur exactly at the next position in that bucket.
    let mut rank = 0;
    for bucket in [false, true] {
        for i in 0..4 {
            if high[i] == bucket {
                assert!(sorted[rank] == tokens[i]);
                rank += 1;
            }
        }
        assert!(rank == starts[1 + usize::from(bucket)]);
    }
    let low = starts[1];
    kani::cover!(reverse && cut == 1 && high[0] == high[3], "reversed tasks with a tie");
    kani::cover!(!reverse && cut == 3 && low == 0, "empty low bucket");
    kani::cover!(cut == 2 && low == 4, "empty high bucket");
}
