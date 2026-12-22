//! Exact initial partition with input-ordered representative verification.
use rayon::prelude::*;
use rustc_hash::FxHashMap;
use std::sync::atomic::{AtomicU32, Ordering};

/// Partition by exact equivalence, retaining each class's earliest member.
/// Hashes must be stable and equal for equivalent nodes. Every proposed
/// nonrepresentative is verified; hashes never establish equality.
pub fn partition(
    par: &bald_par::Par,
    n: usize,
    hash: impl Fn(usize) -> u64 + Sync,
    equal: impl Fn(usize, usize) -> bool + Sync,
) -> (Vec<u32>, usize) {
    assert!(u32::try_from(n).is_ok(), "partition node count exceeds u32");
    if n < 16_384 || rayon::current_num_threads() == 1 {
        return bald_icf_partition::partition(par, n, hash, equal);
    }
    let batches = bald_icf_partition::hash_shards(par, n, &hash);
    // Relaxed stores cost the same as plain ones; the join publishes them.
    let classes = bytemuck::allocation::zeroed_vec::<AtomicU32>(n);
    let count: usize = par
        .into_iter(0..bald_icf_partition::SHARDS)
        .map(|shard| {
            let mut firsts = FxHashMap::default();
            for batch in &batches {
                for &(value, node) in &batch[shard] {
                    let first = *firsts.entry(value).or_insert(node);
                    classes[node as usize].store(first, Ordering::Relaxed);
                }
            }
            firsts.len()
        })
        .sum();
    let mut classes: Vec<u32> = classes.into_iter().map(AtomicU32::into_inner).collect();
    // Revisit candidates in input order, keeping the current object's
    // section, relocation and unwind metadata useful across comparisons.
    let mut failed: Vec<_> = par
        .iter_mut(&mut classes)
        .enumerate()
        .filter_map(|(node, first)| (node != *first as usize && !equal(node, *first as usize)).then_some(node))
        .collect();
    if failed.is_empty() {
        return (classes, count);
    }
    // A node unequal to the first cannot equal any verified member of
    // that class. Partition only failures with the original exact method.
    failed.sort_unstable();
    let (fallback, extra) =
        { bald_icf_partition::partition(par, failed.len(), |i| hash(failed[i]), |a, b| equal(failed[a], failed[b])) };
    for (i, &representative) in fallback.iter().enumerate() {
        classes[failed[i]] = failed[representative as usize] as u32;
    }
    (classes, count + extra)
}

#[cfg(test)]
mod tests;
