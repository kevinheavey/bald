//! Parallel sorting of items whose order follows a numeric position.
//!
//! `par_sort_unstable` partitions the whole slice on one thread before it
//! splits, which leaves a million-item sort mostly serial. When each item has
//! a position that its order is consistent with (an address, a file offset),
//! distributing the items into position ranges is parallel throughout, and
//! the small ranges then sort independently.
use bald_par::{Par, ParIteratorExt};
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
    let sorted =
        distribute(par, items, &position, |range| range.sort_unstable(), |par, range| par.sort_unstable(range));
    *items = sorted;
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
        next[bucket(item)] += 1;
    }
    if next.iter().copied().max().unwrap_or(0) > items.len() * 7 / 8 {
        return None;
    }
    let mut starts = Vec::with_capacity(buckets + 1);
    let mut at = 0;
    for count in &mut next {
        starts.push(at);
        let length = *count;
        *count = at;
        at += length;
    }
    starts.push(items.len());
    let mut sorted = Vec::with_capacity(items.len());
    let slots = &mut sorted.spare_capacity_mut()[..items.len()];
    for item in items {
        let slot = &mut next[bucket(item)];
        slots[*slot].write(*item);
        *slot += 1;
    }
    // A safe key closure can change its answers between passes. Only matched
    // bucket totals prove the scatter initialized every prefix-sum range.
    if next.iter().zip(&starts[1..]).any(|(end, wanted)| end != wanted) {
        return None;
    }
    // SAFETY: matching final cursors prove every slot was initialized once.
    unsafe { sorted.set_len(items.len()) };
    for range in starts.windows(2) {
        let range = &mut sorted[range[0]..range[1]];
        if !range.is_sorted() {
            range.sort_unstable();
        }
    }
    Some(sorted)
}

/// Sort `items` ascending by `key`, whose values order them completely.
pub fn sort_slice_by_key<T: Copy + Send + Sync>(par: &Par, items: &mut [T], key: impl Fn(&T) -> u64 + Sync) {
    if items.len() < DIRECT || rayon::current_num_threads() == 1 {
        par.sort_unstable_by_key(items, &key);
        return;
    }
    let sorted = distribute(
        par,
        items,
        &key,
        |range| range.sort_unstable_by_key(&key),
        |par, range| par.sort_unstable_by_key(range, &key),
    );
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
    let sorted =
        distribute(par, items, &position, |range| range.sort_by_key(&key), |par, range| par.sort_by_key(range, &key));
    let chunk = items.len().div_ceil(rayon::current_num_threads() * 4);
    par.chunks_mut(items, chunk)
        .zip(par.chunks(&sorted, chunk))
        .for_each(|(items, sorted)| items.copy_from_slice(sorted));
}

/// `items` distributed into position ranges, each then sorted by `sort`,
/// or by `large_sort` if it is much larger than the rest.
fn distribute<T: Copy + Send + Sync>(
    par: &Par,
    items: &[T],
    position: &(impl Fn(&T) -> u64 + Sync),
    sort: impl Fn(&mut [T]) + Sync,
    large_sort: impl Fn(&Par, &mut [T]) + Sync,
) -> Vec<T> {
    let n = items.len();
    // About a thousand items per bucket, split at sampled positions: a few
    // outlying positions would otherwise put nearly every item in one
    // bucket of an even split (Chrome debug's .eh_frame_hdr table).
    let buckets = (n >> 10).next_power_of_two();
    let mut sample: Vec<u64> = (0..buckets * 8).map(|index| position(&items[index * n / (buckets * 8)])).collect();
    sample.sort_unstable();
    let splitters: Vec<u64> = (1..buckets).map(|bucket| sample[bucket * 8]).collect();
    let bucket = |item: &T| {
        let at = position(item);
        splitters.partition_point(|&splitter| splitter <= at)
    };
    // Cache the bucket decision, not the key. A safe callback can change
    // its answer, and repeating the splitter search also costs more.
    let (mut sorted, starts) = if u16::try_from(buckets - 1).is_ok() {
        scatter(par, items, buckets, |_, item| bucket(item) as u16)
    } else {
        scatter(par, items, buckets, |_, item| bucket(item))
    };
    let mut ranges = Vec::with_capacity(buckets);
    let mut rest = sorted.as_mut_slice();
    for b in 0..buckets {
        let (range, tail) = rest.split_at_mut(starts[b + 1] - starts[b]);
        ranges.push(range);
        rest = tail;
    }
    // A bucket of many equal positions can still be large: sort those with
    // rayon's own parallel sort instead.
    let large = 8 * n / buckets;
    par.into_iter(ranges).for_each_par(|par, range| {
        if range.len() > large {
            large_sort(par, range);
        } else {
            sort(range);
        }
    });
    sorted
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

// SAFETY: both integer conversions are lossless and deterministic.
unsafe impl BucketId for u16 {}
// SAFETY: the identity conversion preserves the index.
unsafe impl BucketId for usize {}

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
                cursors[id.into()] += 1;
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

impl<'a, B: BucketId> PositionedRow<'a, B> {
    #[inline]
    fn destinations(self) -> impl Iterator<Item = usize> + 'a {
        let plan = self.0;
        plan.ids.iter().map(|&id| {
            let slot = &mut plan.cursors[id.into()];
            let at = *slot;
            *slot += 1;
            at
        })
    }
}

fn scatter<T: Copy + Send + Sync, B: BucketId>(
    par: &Par,
    items: &[T],
    buckets: usize,
    bucket: impl Fn(usize, &T) -> B + Sync,
) -> (std::vec::Vec<T>, Vec<usize>) {
    let n = items.len();
    let chunk = n.div_ceil(rayon::current_num_threads() * 4).max(1);
    let mut plans: Vec<_> = (par.chunks(items, chunk).enumerate())
        .map(|(index, part)| Plan::count(part, index * chunk, buckets, &bucket))
        .collect();
    let (starts, positioned) = prefixes(&mut plans, buckets);
    let mut sorted = std::vec::Vec::<T>::with_capacity(n);
    let destination = sorted.as_mut_ptr() as usize;
    par.chunks(items, chunk).zip(positioned.rows(par)).for_each(|(part, row)| {
        for (item, at) in part.iter().zip(row.destinations()) {
            // SAFETY: the prefix sums partition 0..n by bucket and chunk.
            // The saved integer IDs advance each cursor exactly as many
            // times as counted, so no two writes can share a slot.
            unsafe { (destination as *mut T).add(at).write(*item) };
        }
    });
    // SAFETY: each input contributed one ID and one disjoint write.
    unsafe { sorted.set_len(n) };
    (sorted, starts)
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

#[cfg(kani)]
#[kani::proof]
#[kani::unwind(4)]
fn scatter_regions() {
    let [a, b, c, d]: [usize; 4] = kani::any();
    let total = a as u128 + b as u128 + c as u128 + d as u128;
    kani::assume(total <= usize::MAX as u128);
    let row = |x, y| Plan { cursors: vec![x, y], ids: Vec::<u16>::new() };
    let mut counts = [row(a, b), row(c, d)];
    let (starts, Positioned(counts)) = prefixes(&mut counts, 2);
    let [x, y, z, w] = [counts[0].cursors[0], counts[1].cursors[0], counts[0].cursors[1], counts[1].cursors[1]];
    assert!(x == 0 && x + a == y && y + c == z && z + b == w && w + d == total as usize);
    assert!(starts[0] == 0 && starts[1] == z && starts[2] == total as usize);
}

#[cfg(kani)]
#[kani::proof]
#[kani::unwind(5)]
fn scatter_visits_every_slot_once() {
    let ids: [bool; 4] = kani::any();
    let plan = |part: &[bool]| Plan::count(part, 0, 2, |_, &right| u16::from(right));
    let mut plans = [plan(&ids[..2]), plan(&ids[2..])];
    let (starts, Positioned(plans)) = prefixes(&mut plans, 2);
    let mut written = [false; 4];
    for (worker, plan) in plans.iter_mut().enumerate() {
        for (i, at) in PositionedRow(plan).destinations().enumerate() {
            assert!(!written[at]);
            assert!((at >= starts[1]) == ids[worker * 2 + i]);
            written[at] = true;
        }
    }
    assert!(written == [true; 4]);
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
