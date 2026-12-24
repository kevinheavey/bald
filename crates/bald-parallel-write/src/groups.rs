//! A stable sort of many values by few distinct keys.
//!
//! Millions of a link's sections go to a few dozen output sections and name
//! groups. One pass finds each value's group, one more moves it there, where
//! a radix sort takes a pass for each byte of the key and a comparison sort
//! twenty.

use crate::UninitVec;
use rayon::prelude::*;
use std::ops::Range;

/// Values to a job.
const CHUNK: usize = 16 * 1024;

/// `values` by `key`, those of equal keys in the order they had; `None` if a
/// job's values have more than 256 keys, or if `admits` refuses the distinct
/// keys, which it is given in order.
pub fn sort_by_few<T: Copy + Send + Sync, K: Copy + Ord + Send + Sync>(
    par: &bald_par::Par,
    values: &[T],
    key: impl Fn(&T) -> K + Sync,
    admits: impl FnOnce(&[K]) -> bool,
) -> Option<Vec<T>> {
    /// A job's keys, in no order, how many values have each, and each
    /// value's place among them.
    struct Found<K> {
        keys: Vec<(K, usize)>,
        of: Vec<u8>,
    }
    let found: Vec<Option<Found<K>>> = par
        .chunks(values, CHUNK)
        .map(|chunk| {
            let mut found = Found { keys: Vec::new(), of: Vec::with_capacity(chunk.len()) };
            for value in chunk {
                let key = key(value);
                let at = match found.keys.iter().position(|&(known, _)| known == key) {
                    Some(at) => at,
                    None => {
                        found.keys.push((key, 0));
                        found.keys.len() - 1
                    }
                };
                found.keys[at].1 += 1;
                found.of.push(u8::try_from(at).ok()?);
            }
            Some(found)
        })
        .collect();
    let found = found.into_iter().collect::<Option<Vec<_>>>()?;
    let mut keys: Vec<K> = found.iter().flat_map(|found| found.keys.iter().map(|&(key, _)| key)).collect();
    keys.sort_unstable();
    keys.dedup();
    if !admits(&keys) {
        return None;
    }
    // Where each job's values of each of its keys go: after all of lesser
    // keys, and of the same key from the jobs before.
    let ranks: Vec<Vec<usize>> = (found.iter())
        .map(|found| {
            let rank = |&(key, _): &(K, usize)| keys.partition_point(|&other| other < key);
            found.keys.iter().map(rank).collect()
        })
        .collect();
    let mut next = vec![0usize; keys.len() + 1];
    for (found, ranks) in found.iter().zip(&ranks) {
        for (&(_, count), &rank) in found.keys.iter().zip(ranks) {
            next[rank + 1] += count;
        }
    }
    for rank in 0..keys.len() {
        next[rank + 1] += next[rank];
    }
    let jobs: Vec<(Found<K>, Vec<Range<usize>>)> = (found.into_iter().zip(ranks))
        .map(|(found, ranks)| {
            let places = (found.keys.iter().zip(ranks))
                .map(|(&(_, count), rank)| {
                    let start = next[rank];
                    next[rank] += count;
                    start..start + count
                })
                .collect();
            (found, places)
        })
        .collect();
    let mut sorted = UninitVec::new(values.len());
    let writer = sorted.writer();
    par.chunks(values, CHUNK).zip(jobs).for_each(|(chunk, (found, mut places))| {
        for (&value, at) in chunk.iter().zip(found.of) {
            let slot = places[usize::from(at)].next().expect("each key's values were counted");
            // SAFETY: the counts' sums give each job's values of each key a
            // range of their own, which is consumed once and lies inside.
            unsafe { writer.write(slot, value) };
        }
    });
    // SAFETY: the ranges partition the vector, and as many values as there
    // are slots were written, each to another slot.
    Some(unsafe { sorted.assume_init() })
}

#[cfg(test)]
mod tests {
    use super::{CHUNK, sort_by_few};

    #[test]
    fn values_sort_stably_by_few_keys_and_many_are_refused() {
        bald_test_support_par::par(|par| {
            for count in [0, 1, 7, CHUNK, 3 * CHUNK + 5] {
                for keys in [1, 2, 40, 256] {
                    let values: Vec<(usize, usize)> = (0..count).map(|at| (at * 7919 % keys * 3, at)).collect();
                    let mut expected = values.clone();
                    expected.sort_by_key(|value| value.0);
                    let sorted = sort_by_few(par, &values, |value| value.0, |keys| keys.is_sorted());
                    assert_eq!(sorted, Some(expected), "{count} of {keys}");
                }
            }
            let many: Vec<usize> = (0..CHUNK).collect();
            assert_eq!(sort_by_few(par, &many, |&value| value, |_| true), None);
            assert_eq!(sort_by_few(par, &many, |&value| value % 3, |keys| keys != [0, 1, 2]), None);
        });
    }
}
