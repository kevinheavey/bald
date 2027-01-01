//! Exact initial partition with input-ordered representative verification.
use rayon::prelude::*;
use std::sync::atomic::{AtomicU32, Ordering::Relaxed};

/// Assign each hash a slot containing the first node with that hash.
/// Slot ownership never changes. If a probe sequence fills, every member
/// of the missing hash uses the fallback. Even if the first several nodes
/// race, the smallest index wins within a slot.
fn proposals(par: &bald_par::Par, hashes: &[u64]) -> Vec<u32> {
    // Bound the load for distinct hashes while keeping the table compact
    // when many sections repeat. A zero slot is empty, other slots hold
    // index + 1. Only the slot is shared, all hashes are immutable.
    let len = (hashes.len() + hashes.len() / 4).next_power_of_two();
    let slots = bytemuck::allocation::zeroed_vec::<AtomicU32>(len);
    let insert = |(i, &hash): (usize, &u64)| {
        let mut at = hash as usize & (len - 1);
        let step = (hash >> 32) as usize | 1;
        let proposed = (i + 1) as u32;
        for _ in 0..12 {
            let item = &slots[at];
            let mut observed = item.load(Relaxed);
            if observed == 0 {
                match item.compare_exchange(0, proposed, Relaxed, Relaxed) {
                    Ok(_) => return at as u32,
                    Err(winner) => observed = winner,
                }
            }
            if hashes[observed as usize - 1] == hash {
                if observed > proposed {
                    item.fetch_min(proposed, Relaxed);
                }
                return at as u32;
            }
            at = at.wrapping_add(step) & (len - 1);
        }
        u32::MAX
    };
    let mut result: Vec<_> = par.iter(hashes).enumerate().with_min_len(1024).map(insert).collect();
    par.iter_mut(&mut result).with_min_len(1024).for_each(|at| {
        if *at != u32::MAX {
            *at = slots[*at as usize].load(Relaxed) - 1;
        }
    });
    result
}

/// Partition by exact equivalence, retaining each class's earliest member.
/// Hashes must be stable and equal for equivalent nodes. Every proposed
/// nonrepresentative is verified. Hashes never establish equality.
pub fn partition(
    par: &bald_par::Par,
    n: usize,
    hash: impl Fn(usize) -> u64 + Sync,
    equal: impl Fn(usize, usize) -> bool + Sync,
) -> (Vec<u32>, usize) {
    if n < 16384 || rayon::current_num_threads() == 1 {
        return bald_icf_partition::partition(par, n, hash, equal);
    }
    let (classes, _) = partition_with(par, n, hash, |a, b, _: &mut Vec<()>| equal(a, b));
    let count = par.iter(&classes).enumerate().with_min_len(2048).filter(|&(i, &first)| i == first as usize).count();
    (classes, count)
}

/// Retain the comparisons needed by refinement as equality is checked.
/// The visitor appends only. Failed comparison data is discarded.
pub fn partition_with<T: Send>(
    par: &bald_par::Par,
    n: usize,
    hash: impl Fn(usize) -> u64 + Sync,
    equal: impl Fn(usize, usize, &mut Vec<T>) -> bool + Sync,
) -> (Vec<u32>, Vec<Vec<T>>) {
    const CHUNK: usize = 2048;
    assert!(u32::try_from(n).is_ok(), "partition node count exceeds u32");
    let hashes: Vec<_> = par.into_iter(0..n).with_min_len(1024).map(&hash).collect();
    let mut classes = if n <= 1 << 30 { proposals(par, &hashes) } else { vec![u32::MAX; n] };
    let mut saved: Vec<_> = par
        .chunks_mut(&mut classes, CHUNK)
        .enumerate()
        .map(|(chunk, ids)| {
            let mut watch = Vec::new();
            for (j, first) in ids.iter_mut().enumerate() {
                let i = chunk * CHUNK + j;
                if *first == u32::MAX || i == *first as usize {
                    continue;
                }
                let len = watch.len();
                if !equal(i, *first as usize, &mut watch) {
                    *first = u32::MAX;
                    watch.truncate(len);
                }
            }
            watch
        })
        .collect();
    // A hash that exhausted its probes is absent in full. Among
    // successful proposals, a node that failed exact equality with
    // the first cannot belong with any node accepted for that first.
    let mut failed: Vec<_> = par
        .iter(&classes)
        .enumerate()
        .with_min_len(2048)
        .filter_map(|(i, &id)| (id == u32::MAX).then_some(i))
        .collect();
    if !failed.is_empty() {
        failed.sort_unstable();
        let (fallback, _) = bald_icf_partition::partition(
            par,
            failed.len(),
            |i| hashes[failed[i]],
            |a, b| equal(failed[a], failed[b], &mut Vec::new()),
        );
        let mut watch = Vec::new();
        for (&node, &first) in failed.iter().zip(&fallback) {
            let first = failed[first as usize];
            classes[node] = first as u32;
            if node != first {
                // Replay the accepted comparisons in order, retaining
                // only the records for each actual representative.
                assert!(equal(node, first, &mut watch));
            }
        }
        saved.push(watch);
    }
    (classes, saved)
}
#[cfg(test)]
mod tests;
