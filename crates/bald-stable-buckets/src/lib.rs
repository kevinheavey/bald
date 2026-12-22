#![forbid(unsafe_code)]
//! Grouping records by a small bucket number, keeping their order.
//!
//! The records come as lists built side by side, one per input file.
//! Sorting compact keys and then copying each record once keeps a large
//! grouping off a single thread, which would otherwise read and write every
//! record twice.
use bald_par::Par;
use rayon::prelude::*;

/// Below this many records, counting on one thread is faster.
const PARALLEL: usize = 1 << 13;

/// Records in bucket order.
pub struct Buckets<T> {
    pub items: Vec<T>,
    /// Where each bucket starts, and the end of the last.
    pub starts: Vec<u32>,
}

impl<T> Buckets<T> {
    pub fn range(&self, bucket: usize) -> std::ops::Range<usize> {
        self.starts[bucket] as usize..self.starts[bucket + 1] as usize
    }
}

/// Concatenate `lists` with the records of each bucket together. `None` if a
/// bucket is not below `count`, or there are too many records to number.
pub fn group<T: Copy + Send + Sync>(
    par: &Par,
    lists: &[Vec<T>],
    count: usize,
    bucket: impl Fn(&T) -> usize + Sync,
) -> Option<Buckets<T>> {
    let total = lists.iter().map(Vec::len).sum::<usize>();
    u32::try_from(total).ok()?;
    let mut starts = vec![0u32; count + 1];
    if total < PARALLEL || rayon::current_num_threads() == 1 {
        for item in lists.iter().flatten() {
            *starts[1..].get_mut(bucket(item))? += 1;
        }
        accumulate(&mut starts);
        let mut next = starts.clone();
        let mut items = match lists.iter().flatten().next() {
            Some(&first) => vec![first; total],
            None => Vec::new(),
        };
        for item in lists.iter().flatten() {
            let slot = &mut next[bucket(item)];
            items[*slot as usize] = *item;
            *slot += 1;
        }
        return Some(Buckets { items, starts });
    }
    // Every key is distinct, so an unstable sort keeps the order.
    let mut keys: Vec<(u32, u32, u32)> = par
        .iter(lists)
        .enumerate()
        .flat_map_iter(|(list, items)| {
            let bucket = &bucket;
            items
                .iter()
                .enumerate()
                .map(move |(at, item)| (u32::try_from(bucket(item)).unwrap_or(u32::MAX), list as u32, at as u32))
        })
        .collect();
    par.sort_unstable(&mut keys);
    for &(bucket, ..) in &keys {
        *starts[1..].get_mut(bucket as usize)? += 1;
    }
    accumulate(&mut starts);
    let items = par.iter(&keys).map(|&(_, list, at)| lists[list as usize][at as usize]).collect();
    Some(Buckets { items, starts })
}

fn accumulate(counts: &mut [u32]) {
    let mut sum = 0;
    for count in counts {
        sum += *count;
        *count = sum;
    }
}

#[cfg(test)]
mod tests {
    use super::{Buckets, PARALLEL, group};
    use bald_test_support_par::install;

    fn grouped(threads: usize, lists: &[Vec<u32>], count: usize) -> Option<Buckets<u32>> {
        let pool = rayon::ThreadPoolBuilder::new().num_threads(threads).build().unwrap();
        install(&pool, |par| group(par, lists, count, |item| *item as usize % 7))
    }

    #[test]
    fn both_routes_match_a_stable_sort() {
        for total in [0, 1, 100, PARALLEL as u32 + 1000] {
            // Lists of uneven length, some of them empty.
            let mut lists = vec![Vec::new(); 50];
            for item in 0..total {
                lists[(item as usize / 3 * 7) % 49].push(item.wrapping_mul(2_654_435_761) >> 8);
            }
            let mut expected = lists.concat();
            expected.sort_by_key(|item| item % 7);
            for threads in [1, 4] {
                let found = grouped(threads, &lists, 9).unwrap();
                assert_eq!(found.items, expected, "{total} records on {threads} threads");
                for bucket in 0..9 {
                    let range = found.range(bucket);
                    assert!(found.items[range.clone()].iter().all(|item| *item as usize % 7 == bucket));
                    assert_eq!(range.len(), expected.iter().filter(|item| **item as usize % 7 == bucket).count());
                }
            }
        }
    }

    #[test]
    fn a_bucket_out_of_range_is_refused() {
        for total in [7, PARALLEL as u32 * 2] {
            let lists = [(0..total).collect::<Vec<_>>()];
            assert!(grouped(1, &lists, 6).is_none());
            assert!(grouped(4, &lists, 6).is_none());
            assert!(grouped(4, &lists, 7).is_some());
        }
    }
}
