//! Deterministic recursive balanced partitioning of sparse utility sets.
//!
//! The objective concentrates shared utilities in the same half:
//! sum(count * log2(count + 1)) across both halves. Utilities can represent
//! compression substrings or temporal-profile prefixes. Every split starts
//! from the input order and runs a bounded number of rounds; a round computes
//! what moving each node alone would gain, sorts both halves by that gain and
//! swaps the best pairs while a pair gains. Recursion orders the halves.
//!
//! All sums run in a fixed order and all counts are integers, so the result
//! does not depend on the number of workers.
mod features;
mod numbering;
pub mod sections;

use bald_par::Par;
use rayon::prelude::*;
use std::sync::atomic::{AtomicU32, Ordering::Relaxed};

/// Rounds per split. On Clang's functions, twice as many save 0.07% more of
/// the compressed size and take 40% longer.
const ROUNDS: u32 = 12;
/// Splits at least this large (in nodes plus utility references) share their
/// own rounds between workers; smaller ones run whole on one worker.
const PARALLEL: usize = 1 << 16;
/// Nodes per task inside a shared round.
const CHUNK: usize = 256;
/// The utility is absent from this split, or cannot tell its nodes apart.
const DROPPED: u32 = u32::MAX;

struct Node {
    /// Position in the input, which breaks every tie.
    index: u32,
    right: bool,
    gain: f32,
    utilities: Vec<u32>,
}

/// How often each utility occurs in the two halves.
type Count = [AtomicU32; 2];

/// Return input indices in optimized order. Every utility list must be
/// duplicate-free; the lists are consumed as scratch space.
pub fn order(par: &Par, utilities: Vec<Vec<u32>>) -> Vec<usize> {
    debug_assert!(u32::try_from(utilities.len()).is_ok());
    let width = par.iter(&utilities).map(|list| list.iter().max().map_or(0, |&u| u as usize + 1)).max().unwrap_or(0);
    let mut totals: Vec<Count> = Vec::new();
    totals.resize_with(width, Default::default);
    par.iter(&utilities).for_each(|list| list.iter().for_each(|&utility| add(&totals[utility as usize][0], 1, true)));
    let mut nodes: Vec<Node> = utilities
        .into_iter()
        .enumerate()
        .map(|(index, utilities)| Node { index: index as u32, right: false, gain: 0.0, utilities })
        .collect();
    let costs: Vec<f32> = (0..=nodes.len() + 1).map(|n| (n as f64 * bald_libm::log2(n as f64 + 1.0)) as f32).collect();
    bisect(par, &mut nodes, &totals, 0, &costs, 1);
    nodes.iter().map(|node| node.index as usize).collect()
}

/// Apply `f` to every item, on several workers if `parallel`.
fn each<T: Send>(par: &Par, parallel: bool, items: &mut [T], chunk: usize, f: impl Fn(&mut T) + Sync) {
    if parallel {
        par.chunks_mut(items, chunk).for_each(|items| items.iter_mut().for_each(&f));
    } else {
        items.iter_mut().for_each(f);
    }
}

/// Add one to a count. Alone, a worker needs no atomic read-modify-write.
fn add(count: &AtomicU32, by: u32, parallel: bool) {
    if parallel {
        count.fetch_add(by, Relaxed);
    } else {
        count.store(count.load(Relaxed).wrapping_add(by), Relaxed);
    }
}

/// Order `nodes`, which are in input order. They are `half` of a split whose
/// final counts are `above`, so those say how many nodes have each utility.
/// `path` numbers the split in the recursion tree and seeds its skipped swaps.
fn bisect(par: &Par, nodes: &mut [Node], above: &[Count], half: usize, costs: &[f32], path: u64) {
    let total = nodes.len();
    if total <= 2 {
        return;
    }
    let middle = total / 2;
    for (i, node) in nodes.iter_mut().enumerate() {
        node.right = i >= middle;
    }
    let parallel = total + nodes.iter().map(|node| node.utilities.len()).sum::<usize>() >= PARALLEL;
    let Some(counts) = renumber(par, parallel, nodes, above, half) else {
        // No utility distinguishes these nodes: keep their input order.
        return;
    };
    refine(par, parallel, nodes, &counts, costs, path);
    // The half holding the first input comes first, and each keeps its nodes
    // in input order, so equal nodes never trade places.
    let first = nodes[0].right;
    nodes.sort_by_key(|node| node.right != first);
    let split = nodes.partition_point(|node| node.right == first);
    let (left, right) = nodes.split_at_mut(split);
    if parallel {
        par.join(
            |par| bisect(par, left, &counts, usize::from(first), costs, path * 2),
            |par| bisect(par, right, &counts, usize::from(!first), costs, path * 2 + 1),
        );
    } else {
        bisect(par, left, &counts, usize::from(first), costs, path * 2);
        bisect(par, right, &counts, usize::from(!first), costs, path * 2 + 1);
    }
}

/// Drop the utilities that one node or every node has: they gain nothing here
/// or in any smaller split. Number the others densely and count them by half.
fn renumber(par: &Par, parallel: bool, nodes: &mut [Node], above: &[Count], half: usize) -> Option<Vec<Count>> {
    let mut counts = Vec::new();
    let numbers: Vec<u32> = above
        .iter()
        .map(|count| {
            let total = count[half].load(Relaxed);
            if total <= 1 || total as usize == nodes.len() {
                return DROPPED;
            }
            counts.push([AtomicU32::new(0), AtomicU32::new(total)]);
            counts.len() as u32 - 1
        })
        .collect();
    if counts.is_empty() {
        return None;
    }
    each(par, parallel, nodes, CHUNK, |node| {
        node.utilities.retain_mut(|utility| {
            *utility = numbers[*utility as usize];
            *utility != DROPPED
        });
        if !node.right {
            node.utilities.iter().for_each(|&utility| add(&counts[utility as usize][0], 1, parallel));
        }
    });
    for [left, right] in &mut counts {
        *right.get_mut() -= *left.get_mut();
    }
    Some(counts)
}

fn refine(par: &Par, parallel: bool, nodes: &mut [Node], counts: &[Count], costs: &[f32], path: u64) {
    // What one node leaving the left (right) half gains per utility.
    let mut gains = vec![[0f32; 2]; counts.len()];
    let mut halves: [Vec<(f32, u32)>; 2] = Default::default();
    for round in 0..ROUNDS {
        let gain = |(gain, count): (&mut [f32; 2], &Count)| {
            let [left, right] = count.each_ref().map(|half| half.load(Relaxed) as usize);
            // Leaving a half without the utility never happens.
            let leave = |from: usize, to: usize| {
                if from == 0 { 0.0 } else { (costs[to + 1] - costs[to]) - (costs[from] - costs[from - 1]) }
            };
            *gain = [leave(left, right), leave(right, left)];
        };
        if parallel {
            par.iter_mut(&mut gains).zip(par.iter(counts)).with_min_len(1 << 14).for_each(gain);
        } else {
            gains.iter_mut().zip(counts).for_each(gain);
        }
        each(par, parallel, nodes, CHUNK, |node| {
            let half = usize::from(node.right);
            node.gain = node.utilities.iter().map(|&utility| gains[utility as usize][half]).sum();
        });
        for half in &mut halves {
            half.clear();
        }
        for (i, node) in nodes.iter().enumerate() {
            halves[usize::from(node.right)].push((node.gain, i as u32));
        }
        // Positions are unique, so this is a total order.
        let best = |a: &(f32, u32), b: &(f32, u32)| b.0.total_cmp(&a.0).then(a.1.cmp(&b.1));
        let [left, right] = &mut halves;
        if parallel {
            par.join(|par| par.sort_unstable_by(left, best), |par| par.sort_unstable_by(right, best));
        } else {
            left.sort_unstable_by(best);
            right.sort_unstable_by(best);
        }
        if left[0].0 + right[0].0 <= 0.0 {
            break;
        }
        // Pairs move at once, so two groups that want to meet can chase each
        // other between the halves. Holding back a few nodes of each half
        // breaks the symmetry.
        let ready = |node: &&(f32, u32)| !held(path, round, node.1);
        let moved: Vec<(u32, u32)> = left
            .iter()
            .filter(ready)
            .zip(right.iter().filter(ready))
            .take_while(|(left, right)| left.0 + right.0 > 0.0)
            .map(|(left, right)| (left.1, right.1))
            .collect();
        let shift = |&(left, right): &(u32, u32)| {
            for (node, from) in [(left, 0), (right, 1)] {
                for &utility in &nodes[node as usize].utilities {
                    let count = &counts[utility as usize];
                    add(&count[from], u32::MAX, parallel);
                    add(&count[1 - from], 1, parallel);
                }
            }
        };
        if parallel {
            par.iter(&moved).with_min_len(CHUNK).for_each(shift);
        } else {
            moved.iter().for_each(shift);
        }
        for (left, right) in moved {
            nodes[left as usize].right = true;
            nodes[right as usize].right = false;
        }
    }
}

/// Whether a node stays where it is this round: one in eight, by a hash.
fn held(path: u64, round: u32, node: u32) -> bool {
    let mut x = (path << 6 | u64::from(round)).wrapping_mul(0x9e37_79b9_7f4a_7c15) ^ u64::from(node);
    x = (x ^ x >> 30).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    x = (x ^ x >> 27).wrapping_mul(0x94d0_49bb_1331_11eb);
    x >> 61 == 0
}

#[cfg(test)]
mod tests {
    fn order(utilities: Vec<Vec<u32>>) -> Vec<usize> {
        bald_test_support_par::par(|par| super::order(par, utilities))
    }
    #[test]
    fn clusters_interleaved_families_and_preserves_ties() {
        let utilities: Vec<_> = (0..64).map(|i| vec![i % 8]).collect();
        let result = order(utilities.clone());
        assert_eq!(result.len(), 64);
        for group in result.as_chunks::<8>().0 {
            assert!(group.iter().all(|&n| utilities[n] == utilities[group[0]]));
        }
        assert_eq!(order(vec![Vec::new(); 31]), (0..31).collect::<Vec<_>>());
        assert_eq!(result, order(utilities.clone()));
    }
    #[test]
    fn thousands_of_sections_with_universal_and_family_utilities() {
        let utilities: Vec<_> = (0..4096).map(|i| vec![0, 1 + i % 64]).collect();
        let result = order(utilities.clone());
        let mut permutation = result.clone();
        permutation.sort_unstable();
        assert_eq!(permutation, (0..4096).collect::<Vec<_>>());
        for family in result.as_chunks::<64>().0 {
            assert!(family.iter().all(|&n| utilities[n] == utilities[family[0]]));
        }
    }
}
