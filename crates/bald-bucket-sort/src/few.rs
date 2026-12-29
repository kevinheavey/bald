//! A stable sort of values that have few distinct keys, such as output sections with the starts of names: one pass finds
//! the keys and counts them, another puts each value in its place. A comparison sort moves everything some twenty times.

use crate::{Plan, Positioned, place, prefixes};
use bald_par::Par;
use rayon::prelude::*;

/// Values to a job.
const CHUNK: usize = 16 * 1024;

/// `values` by `key`, those of equal keys in the order they had; `None` if a
/// job's values have more than 256 keys.
pub fn sort_by_few<T: Copy + Send + Sync, K: Copy + Ord + Send + Sync>(
    par: &Par,
    values: &[T],
    key: impl Fn(&T) -> K + Sync,
) -> Option<Vec<T>> {
    let found: Vec<Option<Found<K>>> = par.chunks(values, CHUNK).map(|chunk| find(chunk, &key)).collect();
    let found = found.into_iter().collect::<Option<Vec<_>>>()?;
    let keys = distinct(&found);
    let mut plans = positions(found, &keys);
    Some(place(par, values, CHUNK, Positioned(&mut plans)))
}

/// A job's keys, in no order, with how many values have each, and each value's place among them.
struct Found<K> {
    keys: Vec<K>,
    plan: Plan<u8>,
}

fn find<T, K: Copy + Eq>(chunk: &[T], key: impl Fn(&T) -> K) -> Option<Found<K>> {
    let mut keys: Vec<K> = Vec::new();
    let mut counts: Vec<usize> = Vec::new();
    let mut ids = Vec::with_capacity(chunk.len());
    for value in chunk {
        let key = key(value);
        let at = match keys.iter().position(|&known| known == key) {
            Some(at) => at,
            None => {
                keys.push(key);
                counts.push(0);
                keys.len() - 1
            }
        };
        counts[at] += 1;
        ids.push(u8::try_from(at).ok()?);
    }
    Some(Found { keys, plan: Plan { cursors: counts, ids } })
}

/// All jobs' keys in order, each once.
fn distinct<K: Copy + Ord>(found: &[Found<K>]) -> Vec<K> {
    let mut all = Vec::new();
    for found in found {
        all.extend_from_slice(&found.keys);
    }
    all.sort_unstable();
    let mut keys: Vec<K> = Vec::with_capacity(all.len());
    for &key in &all {
        if keys.last().is_none_or(|&last| last != key) {
            keys.push(key);
        }
    }
    keys
}

/// Where the values of each job go, by the job's own numbers for its keys.
fn positions<K: Copy + Ord>(found: Vec<Found<K>>, keys: &[K]) -> Vec<Plan<u8>> {
    let (mut ranked, mut plans) = (Vec::with_capacity(found.len()), Vec::with_capacity(found.len()));
    for found in &found {
        let ranks = ranks(&found.keys, keys);
        plans.push(Plan::<u8> { cursors: spread(&found.plan.cursors, &ranks, keys.len()), ids: Vec::new() });
        ranked.push(ranks);
    }
    prefixes(&mut plans, keys.len());
    let mut own = Vec::with_capacity(found.len());
    for (at, found) in found.into_iter().enumerate() {
        own.push(Plan { cursors: gather(&plans[at].cursors, &ranked[at]), ids: found.plan.ids });
    }
    own
}

/// The place of each of `keys` in `all`, which has them in order.
fn ranks<K: Copy + Ord>(keys: &[K], all: &[K]) -> Vec<usize> {
    let mut ranks = Vec::with_capacity(keys.len());
    for &key in keys {
        ranks.push(all.partition_point(|&other| other < key));
    }
    ranks
}

/// `counts` at their `ranks`, and zero elsewhere.
fn spread(counts: &[usize], ranks: &[usize], len: usize) -> Vec<usize> {
    let mut all = vec![0; len];
    for (at, &rank) in ranks.iter().enumerate() {
        all[rank] = counts[at];
    }
    all
}

/// What `all` has at `ranks`.
fn gather(all: &[usize], ranks: &[usize]) -> Vec<usize> {
    let mut own = Vec::with_capacity(ranks.len());
    for &rank in ranks {
        own.push(all[rank]);
    }
    own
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
                    let sorted = sort_by_few(par, &values, |value| value.0);
                    assert_eq!(sorted, Some(expected), "{count} of {keys}");
                }
            }
            let many: Vec<usize> = (0..CHUNK).collect();
            assert_eq!(sort_by_few(par, &many, |&value| value), None);
        });
    }
}
