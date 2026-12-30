//! Parallel sorting of items whose order follows a numeric position.
//!
//! `par_sort_unstable` partitions the whole slice on one thread before it
//! splits, which leaves a million-item sort mostly serial. When each item has
//! a position that its order is consistent with (an address, a file offset),
//! distributing the items into position ranges is parallel throughout, and
//! the small ranges then sort independently.
pub mod few;

use bald_par::{Par, ParIteratorExt};
use bald_parallel_write::{SharedInit, UninitVec};
use rayon::prelude::*;

/// Below this, rayon's own sort is faster than distributing.
const DIRECT: usize = 1 << 18;

/// Sort `items` ascending. `position` must be monotonic in the order:
/// `a < b` implies `position(a) <= position(b)`.
pub fn sort_by_position<T: Ord + Copy + Send + Sync>(
    par: &Par,
    items: &mut Vec<T>,
    position: impl Fn(&T) -> u64 + Sync,
) {
    let n = items.len();
    // Multithreaded, the one-thread pass over position ranges saves CPU
    // below `DIRECT` but lengthens the write: Blender release +3% wall.
    if n >= 4096 && rayon::current_num_threads() == 1 {
        if items.is_sorted() {
            return;
        }
        if let Some(sorted) = serial_ranges(items, &position) {
            *items = sorted;
            return;
        }
    }
    if n < DIRECT || rayon::current_num_threads() == 1 {
        par.sort_unstable(items);
        return;
    }
    *items = distribute(par, items, &position, &Ascending);
}

/// Layout groups preserve local order but interleave widely separated addresses.
/// Partitioning by their high position bits restores small, mostly sorted runs.
/// Full comparisons inside each range preserve the ordering of equal positions.
fn serial_ranges<T: Ord + Copy>(items: &[T], position: &impl Fn(&T) -> u64) -> Option<Vec<T>> {
    let (min, max) = items.iter().fold((u64::MAX, 0), |(min, max), item| {
        let key = position(item);
        (min.min(key), max.max(key))
    });
    if min == max {
        return None;
    }
    let shift = (64 - (min ^ max).leading_zeros()).saturating_sub(10);
    let base = min >> shift;
    let buckets = ((max >> shift) - base + 1) as usize;
    let bucket = |item: &T| ((position(item) >> shift) - base) as usize;
    let mut next = vec![0usize; buckets];
    for item in items {
        advance(&mut next, bucket(item));
    }
    let starts = starts(&next, items.len())?;
    next.copy_from_slice(&starts[..buckets]);
    let mut sorted = UninitVec::new(items.len());
    let slots = sorted.slots_mut();
    for item in items {
        slots[advance(&mut next, bucket(item))].write(*item);
    }
    // A safe key closure can change its answers between passes. Only matched
    // bucket totals prove the scatter initialized every prefix-sum range.
    if next != starts[1..] {
        return None;
    }
    // SAFETY: matching final cursors prove every slot was initialized once.
    let mut sorted = unsafe { sorted.assume_init() };
    for b in 0..buckets {
        let range = &mut sorted[starts[b]..starts[b + 1]];
        if !range.is_sorted() {
            range.sort_unstable();
        }
    }
    Some(sorted)
}

/// The start of each bucket, with `total` last, from their lengths. `None` if
/// one bucket has nearly all items.
fn starts(lengths: &[usize], total: usize) -> Option<Vec<usize>> {
    let mut starts = Vec::with_capacity(lengths.len() + 1);
    let mut at = 0;
    for &length in lengths {
        if length > total * 7 / 8 {
            return None;
        }
        starts.push(at);
        at += length;
    }
    starts.push(total);
    Some(starts)
}

/// Sort `items` ascending by `key`, whose values order them completely.
pub fn sort_slice_by_key<T: Copy + Send + Sync>(par: &Par, items: &mut [T], key: impl Fn(&T) -> u64 + Sync) {
    if items.len() < DIRECT || rayon::current_num_threads() == 1 {
        par.sort_unstable_by_key(items, &key);
        return;
    }
    let sorted = distribute(par, items, &key, &ByKey(&key));
    let chunk = items.len().div_ceil(rayon::current_num_threads() * 4);
    par.chunks_mut(items, chunk)
        .zip(par.chunks(&sorted, chunk))
        .for_each(|(items, sorted)| items.copy_from_slice(sorted));
}

/// Stable sort of `items` by `key`, given a `position` monotonic in it:
/// `key(a) < key(b)` implies `position(a) <= position(b)`. Items with equal
/// keys keep their order (the scatter keeps each range's input order).
pub fn stable_sort_slice_by_key<T: Copy + Send + Sync, K: Ord>(
    par: &Par,
    items: &mut [T],
    position: impl Fn(&T) -> u64 + Sync,
    key: impl Fn(&T) -> K + Sync,
) {
    if items.len() < DIRECT || rayon::current_num_threads() == 1 {
        par.sort_by_key(items, &key);
        return;
    }
    let sorted = distribute(par, items, &position, &StableByKey(&key));
    let chunk = items.len().div_ceil(rayon::current_num_threads() * 4);
    par.chunks_mut(items, chunk)
        .zip(par.chunks(&sorted, chunk))
        .for_each(|(items, sorted)| items.copy_from_slice(sorted));
}

/// How to sort the items of one position range.
trait SortRange<T>: Sync {
    fn sort(&self, range: &mut [T]);
    /// The same for a range that is much larger than the rest.
    fn sort_large(&self, par: &Par, range: &mut [T]);
}

struct Ascending;
struct ByKey<'a, F>(&'a F);
struct StableByKey<'a, F>(&'a F);

impl<T: Ord + Send> SortRange<T> for Ascending {
    #[inline]
    fn sort(&self, range: &mut [T]) {
        range.sort_unstable();
    }

    #[inline]
    fn sort_large(&self, par: &Par, range: &mut [T]) {
        par.sort_unstable(range);
    }
}

impl<T: Send, F: Fn(&T) -> u64 + Sync> SortRange<T> for ByKey<'_, F> {
    #[inline]
    fn sort(&self, range: &mut [T]) {
        range.sort_unstable_by_key(self.0);
    }

    #[inline]
    fn sort_large(&self, par: &Par, range: &mut [T]) {
        par.sort_unstable_by_key(range, self.0);
    }
}

impl<T: Send, K: Ord, F: Fn(&T) -> K + Sync> SortRange<T> for StableByKey<'_, F> {
    #[inline]
    fn sort(&self, range: &mut [T]) {
        range.sort_by_key(self.0);
    }

    #[inline]
    fn sort_large(&self, par: &Par, range: &mut [T]) {
        par.sort_by_key(range, self.0);
    }
}

/// `items` distributed into position ranges, each then sorted by `sort`.
fn distribute<T: Copy + Send + Sync>(
    par: &Par,
    items: &[T],
    position: &(impl Fn(&T) -> u64 + Sync),
    sort: &impl SortRange<T>,
) -> Vec<T> {
    let n = items.len();
    // About a thousand items per bucket, split at sampled positions: a few
    // outlying positions would otherwise put nearly every item in one
    // bucket of an even split (Chrome debug's .eh_frame_hdr table).
    let buckets = (n >> 10).next_power_of_two();
    let splitters = splitters(items, buckets, position);
    // Cache the bucket decision, not the key. A safe callback can change
    // its answer, and repeating the splitter search also costs more.
    let (mut sorted, starts) = if u16::try_from(buckets - 1).is_ok() {
        scatter(par, items, buckets, |_, item| bucket_of(&splitters, position(item)) as u16)
    } else {
        scatter(par, items, buckets, |_, item| bucket_of(&splitters, position(item)))
    };
    let ranges = ranges(&mut sorted, &starts, buckets);
    // A bucket of many equal positions can still be large: sort those with
    // rayon's own parallel sort instead.
    let large = 8 * n / buckets;
    par.into_iter(ranges).for_each_par(|par, range| {
        if range.len() > large {
            sort.sort_large(par, range);
        } else {
            sort.sort(range);
        }
    });
    sorted
}

/// The positions at which all buckets but the first start, from a sample of
/// eight items per bucket.
fn splitters<T>(items: &[T], buckets: usize, position: &impl Fn(&T) -> u64) -> Vec<u64> {
    let mut sample = Vec::with_capacity(buckets * 8);
    for index in 0..buckets * 8 {
        sample.push(position(&items[index * items.len() / (buckets * 8)]));
    }
    sample.sort_unstable();
    let mut splitters = Vec::with_capacity(buckets - 1);
    for bucket in 1..buckets {
        splitters.push(sample[bucket * 8]);
    }
    splitters
}

/// How many splitters are at or below `at`.
#[inline]
fn bucket_of(splitters: &[u64], at: u64) -> usize {
    splitters.partition_point(|&splitter| splitter <= at)
}

/// The range of each bucket.
fn ranges<'a, T>(sorted: &'a mut [T], starts: &[usize], buckets: usize) -> Vec<&'a mut [T]> {
    let mut ranges = Vec::with_capacity(buckets);
    let mut rest = sorted;
    for b in 0..buckets {
        let (range, tail) = rest.split_at_mut(starts[b + 1] - starts[b]);
        ranges.push(range);
        rest = tail;
    }
    ranges
}

/// `items` in ascending order of `bucket`, which is given each item's index
/// too, and each bucket's start in them, with the end last. Items of one
/// bucket keep their order.
///
/// # Panics
///
/// If `bucket` returns `buckets` or more.
pub fn distribute_stable<T: Copy + Send + Sync>(
    par: &Par,
    items: &[T],
    buckets: usize,
    bucket: impl Fn(usize, &T) -> u16 + Sync,
) -> (Vec<T>, Vec<usize>) {
    scatter(par, items, buckets, bucket)
}

/// # Safety
/// A saved ID must always convert to the same index. Scatter relies
/// on this when it replays the decisions made by the counting pass.
unsafe trait BucketId: Copy + Into<usize> + Send + Sync {}

// SAFETY: all integer conversions are lossless and deterministic.
unsafe impl BucketId for u8 {}
// SAFETY: as above.
unsafe impl BucketId for u16 {}
// SAFETY: the identity conversion preserves the index.
unsafe impl BucketId for usize {}

/// Returns a bucket's cursor and moves it on. Counting and placing take the
/// same steps, so a placed item gets a slot that the prefix sums set aside.
#[inline(always)]
fn advance(cursors: &mut [usize], bucket: usize) -> usize {
    let slot = &mut cursors[bucket];
    let at = *slot;
    *slot += 1;
    at
}

struct Plan<B> {
    cursors: Vec<usize>,
    ids: Vec<B>,
}

impl<B: BucketId> Plan<B> {
    fn count<T>(items: &[T], first: usize, buckets: usize, bucket: impl Fn(usize, &T) -> B) -> Self {
        let mut cursors = vec![0; buckets];
        let ids = items
            .iter()
            .enumerate()
            .map(|(at, item)| {
                let id = bucket(first + at, item);
                advance(&mut cursors, id.into());
                id
            })
            .collect();
        Self { cursors, ids }
    }
}

/// Counted cursors are private to the prefix pass. Only its result
/// offers the disjoint destinations used by scatter.
struct Positioned<'a, B>(&'a mut [Plan<B>]);

struct PositionedRow<'a, B>(&'a mut Plan<B>);

impl<'a, B: BucketId> Positioned<'a, B> {
    fn rows(self, par: &Par) -> impl IndexedParallelIterator<Item = PositionedRow<'a, B>> {
        par.iter_mut(self.0).map(PositionedRow)
    }
}

impl<B: BucketId> PositionedRow<'_, B> {
    /// Write each item of `part`, the row's chunk, to its slot.
    #[inline]
    fn place<T: Copy>(self, part: &[T], sorted: SharedInit<'_, T>) {
        let Plan { cursors, ids } = self.0;
        for (item, &id) in part.iter().zip(ids.iter()) {
            let at = advance(cursors, id.into());
            // SAFETY: the prefix sums partition the slots by bucket and
            // chunk. The saved integer IDs advance each cursor exactly as
            // many times as counted, so no two writes can share a slot.
            unsafe { sorted.write(at, *item) };
        }
    }
}

/// The items at the slots that the prefix sums give them, from rows counted
/// over the same chunks.
fn place<T: Copy + Send + Sync, B: BucketId>(
    par: &Par,
    items: &[T],
    chunk: usize,
    positioned: Positioned<'_, B>,
) -> Vec<T> {
    let mut sorted = UninitVec::new(items.len());
    let writer = sorted.writer();
    par.chunks(items, chunk).zip(positioned.rows(par)).for_each(|(part, row)| row.place(part, writer));
    // SAFETY: each input contributed one ID and one disjoint write.
    unsafe { sorted.assume_init() }
}

fn scatter<T: Copy + Send + Sync, B: BucketId>(
    par: &Par,
    items: &[T],
    buckets: usize,
    bucket: impl Fn(usize, &T) -> B + Sync,
) -> (Vec<T>, Vec<usize>) {
    let chunk = items.len().div_ceil(rayon::current_num_threads() * 4).max(1);
    let mut plans: Vec<_> = (par.chunks(items, chunk).enumerate())
        .map(|(index, part)| Plan::count(part, index * chunk, buckets, &bucket))
        .collect();
    let (starts, positioned) = prefixes(&mut plans, buckets);
    (place(par, items, chunk, positioned), starts)
}

#[inline(always)]
fn prefixes<B>(plans: &mut [Plan<B>], buckets: usize) -> (Vec<usize>, Positioned<'_, B>) {
    let mut starts = Vec::with_capacity(buckets + 1);
    let mut at = 0;
    for b in 0..buckets {
        starts.push(at);
        for plan in plans.iter_mut() {
            let count = plan.cursors[b];
            plan.cursors[b] = at;
            at += count;
        }
    }
    starts.push(at);
    (starts, Positioned(plans))
}

#[cfg(test)]
mod tests {
    use super::*;
    use bald_test_support_par::install;

    #[test]
    fn single_thread_group_permutations_preserve_full_tuple_order() {
        let pool = rayon::ThreadPoolBuilder::new().num_threads(1).build().unwrap();
        for count in [4096u64, 100_000] {
            for base in [0, u64::MAX - count * 6] {
                let mut items: Vec<_> =
                    (0..count).map(|i| (base + (i % 5) * count + i / 15, (count - i) % 17, i as u32)).collect();
                let mut expected = items.clone();
                expected.sort_unstable();
                install(&pool, |par| sort_by_position(par, &mut items, |item| item.0));
                assert_eq!(items, expected);
            }
        }
        for range in [1u64, 7] {
            let mut items: Vec<_> = (0..20_000u64).map(|i| (i % range, 20_000 - i)).collect();
            let mut expected = items.clone();
            expected.sort_unstable();
            install(&pool, |par| sort_by_position(par, &mut items, |item| item.0));
            assert_eq!(items, expected);
        }
    }

    #[test]
    fn changing_scatter_keys_fall_back_before_reading_uninitialized_slots() {
        use std::sync::atomic::{AtomicUsize, Ordering};
        let pool = rayon::ThreadPoolBuilder::new().num_threads(1).build().unwrap();
        let count = 8192;
        let mut items: Vec<_> = (0..count as u64).rev().map(|key| (key, key)).collect();
        let mut expected = items.clone();
        expected.sort_unstable();
        let reads = AtomicUsize::new(0);
        install(&pool, |par| {
            sort_by_position(par, &mut items, |item| {
                if reads.fetch_add(1, Ordering::Relaxed) < 2 * count { item.0 } else { 0 }
            })
        });
        assert_eq!(items, expected);
        assert!(reads.load(Ordering::Relaxed) >= 3 * count);
    }

    #[test]
    fn distribution_is_stable_and_passes_each_index() {
        let pool = rayon::ThreadPoolBuilder::new().num_threads(3).build().unwrap();
        for count in [0u32, 1, 11, 12, 13, 5000] {
            let items: Vec<u32> = (0..count).map(|i| i.wrapping_mul(0x9e37_79b9)).collect();
            let (sorted, starts) = install(&pool, |par| {
                distribute_stable(par, &items, 7, |index, &item| {
                    assert_eq!(items[index], item);
                    (item % 7) as u16
                })
            });
            let mut expected = items.clone();
            expected.sort_by_key(|item| item % 7);
            assert_eq!(sorted, expected);
            let wanted: Vec<usize> = (0..=7).map(|b| expected.partition_point(|item| item % 7 < b)).collect();
            assert_eq!(starts, wanted);
        }
    }

    #[test]
    #[should_panic]
    fn distribution_rejects_a_bucket_past_the_last() {
        let pool = rayon::ThreadPoolBuilder::new().num_threads(2).build().unwrap();
        install(&pool, |par| distribute_stable(par, &[1u8, 2], 2, |_, &item| item.into()));
    }

    #[test]
    fn parallel_scatter_reuses_counted_buckets() {
        use std::sync::atomic::{AtomicUsize, Ordering};
        let pool = rayon::ThreadPoolBuilder::new().num_threads(2).build().unwrap();
        let mut items: Vec<_> = (0..DIRECT as u64).rev().collect();
        let reads = AtomicUsize::new(0);
        let expected = DIRECT + (DIRECT >> 10) * 8;
        install(&pool, |par| {
            sort_by_position(par, &mut items, |&value| {
                assert!(reads.fetch_add(1, Ordering::Relaxed) < expected);
                value
            })
        });
        assert!(items.into_iter().eq(0..DIRECT as u64));
    }

    #[test]
    fn matches_a_plain_sort() {
        let mut state = 0x9e37_79b9_7f4a_7c15u64;
        let mut next = || {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            state
        };
        for (n, range) in [(10, 100), (400_000, 1 << 40), (300_000, 50), (500_000, 1), (400_000, 0)] {
            // Range 0: clustered positions with a few far outliers.
            let mut items: Vec<(u64, u64)> = (0..n)
                .map(|i| match range {
                    0 if i % 1000 == 0 => (u64::MAX - next() % 1000, next()),
                    0 => (next() % 100_000, next()),
                    _ => (next() % range, next()),
                })
                .collect();
            let mut expected = items.clone();
            expected.sort_unstable();
            bald_test_support_par::par(|par| sort_by_position(par, &mut items, |&(at, _)| at));
            assert_eq!(items, expected);
            let mut keyed: Vec<(u64, u64)> = expected.iter().rev().map(|&(_, b)| (b, b)).collect();
            bald_test_support_par::par(|par| sort_slice_by_key(par, &mut keyed, |&(key, _)| key));
            assert!(keyed.windows(2).all(|pair| pair[0].0 <= pair[1].0));
        }
    }
}
