//! Refine a large initial partition by following differences between
//! each member and its representative. A pair of identical references
//! stays equal through every split, even if its common target moves.
use bald_icf_types::CandidateId;
use rayon::prelude::*;

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) struct Edge {
    node: u32,
    first: u32,
    left: u32,
    right: u32,
}

// A run covers up to 2048 nodes. One extra entry signals that the
// general refiner should take over for an unusually dense run.
const LIMIT: usize = 1 << 14;

#[inline]
pub(super) fn remember(edges: &mut Vec<Edge>, node: usize, first: usize, left: CandidateId, right: CandidateId) {
    if left == right || edges.len() > LIMIT {
        return;
    }
    let edge = Edge { node: node as u32, first: first as u32, left: left.index() as u32, right: right.index() as u32 };
    if edges.last() != Some(&edge) {
        edges.push(edge);
    }
}

/// Return true at a fixed point. On a long chain or dense graph, leave
/// an exact intermediate partition for the general refiner to continue.
pub(super) fn refine(
    par: &bald_par::Par,
    classes: &mut [u32],
    mut work: Vec<Vec<Edge>>,
    hash: impl Fn(usize, &[u32]) -> u64 + Sync,
    equal: impl Fn(usize, usize, &[u32]) -> bool + Sync,
    rebuild: impl Fn(usize, usize, &mut Vec<Edge>) + Sync,
) -> bool {
    for _ in 0..12 {
        if work.iter().any(|block| block.len() > LIMIT)
            || work.iter().map(Vec::len).sum::<usize>() > classes.len().saturating_mul(4)
        {
            return false;
        }
        // Every node's differences are consecutive within a block. Once
        // a node leaves its representative it can never return, since a
        // class only splits. Its previous records can then be ignored.
        let mut changed: Vec<_> = par
            .iter(&work)
            .flat_map_iter(|block| {
                let classes = &*classes;
                let mut last = u32::MAX;
                block.iter().filter_map(move |&Edge { node, first, left, right }| {
                    if last != node
                        && classes[left as usize] != classes[right as usize]
                        && classes[node as usize] == first
                    {
                        last = node;
                        Some(node as usize)
                    } else {
                        None
                    }
                })
            })
            .collect();
        if changed.is_empty() {
            return true;
        }
        // Decide every split against the same snapshot. Keep the first
        // member of each new subclass, as in the full partitioner.
        changed.sort_unstable();
        let (next, _) = bald_icf_initial::partition(
            par,
            changed.len(),
            |i| hash(changed[i], classes),
            |a, b| {
                let (a, b) = (changed[a], changed[b]);
                classes[a] == classes[b] && equal(a, b, classes)
            },
        );
        for (i, &node) in changed.iter().enumerate() {
            classes[node] = changed[next[i] as usize] as u32;
        }
        // Record the differences to the new representative even when
        // the compared targets already split in this very round.
        let extra: Vec<_> = par
            .chunks(&changed, 2048)
            .map(|nodes| {
                let mut edges = Vec::new();
                for &node in nodes {
                    let first = classes[node] as usize;
                    if node != first {
                        rebuild(node, first, &mut edges);
                    }
                }
                edges
            })
            .collect();
        work.extend(extra);
    }
    false
}

#[cfg(test)]
mod tests {
    use super::{Edge, LIMIT, refine, remember};
    use bald_icf_types::CandidateId;

    // Compare with simultaneous full splitting. All members start in
    // input order and use the same number of outgoing references.
    fn check(par: &bald_par::Par, initial: Vec<u32>, refs: &[[usize; 3]]) -> bool {
        let hash = |i: usize, classes: &[u32]| {
            refs[i].iter().fold(u64::from(classes[i]), |h, &id| h.rotate_left(11) ^ u64::from(classes[id]))
        };
        let equal =
            |a: usize, b: usize, classes: &[u32]| refs[a].iter().zip(&refs[b]).all(|(&x, &y)| classes[x] == classes[y]);
        let rebuild = |node: usize, first: usize, edges: &mut Vec<Edge>| {
            for (&x, &y) in refs[node].iter().zip(&refs[first]) {
                remember(
                    edges,
                    node,
                    first,
                    CandidateId::from_usize_unchecked(x),
                    CandidateId::from_usize_unchecked(y),
                );
            }
        };
        let mut edges = Vec::new();
        for (i, &first) in initial.iter().enumerate() {
            rebuild(i, first as usize, &mut edges);
        }
        let mut expected = initial.clone();
        while !bald_icf_partition::split_classes(par, &mut expected, hash, equal).is_empty() {}
        let mut actual = initial;
        let done = refine(par, &mut actual, vec![edges], hash, equal, rebuild);
        if !done {
            actual = bald_icf_partition::refine_classes(par, actual, |i| refs[i].iter().copied(), hash, equal);
        }
        assert_eq!(actual, expected);
        done
    }

    #[test]
    fn new_pair_within_a_split_class_is_compared_again() {
        // 1 and 2 leave 0 together, but 4 and 5 split simultaneously.
        // On the next pass 2 must leave its new representative 1.
        bald_test_support_par::par(|par| {
            assert!(check(par, vec![0, 0, 0, 3, 4, 4], &[[3; 3], [4; 3], [5; 3], [3; 3], [3; 3], [4; 3]]));
        });
    }

    #[test]
    fn long_chain_continues_from_the_partial_partition() {
        bald_test_support_par::par(|par| {
            let refs: Vec<_> = (0usize..40).map(|i| [i.saturating_sub(1); 3]).collect();
            let mut initial = vec![1; refs.len()];
            initial[0] = 0;
            assert!(!check(par, initial, &refs));
        });
    }

    #[test]
    fn cycles_and_repeated_targets_agree_with_full_splitting() {
        let pool = rayon::ThreadPoolBuilder::new().num_threads(4).build().unwrap();
        bald_test_support_par::install(&pool, |par| {
            let mut state = 1u32;
            let mut completed = 0;
            for k in 0..512 {
                let mut next = |n: usize| {
                    state = state.wrapping_mul(1664525).wrapping_add(1013904223);
                    (state >> 8) as usize % n
                };
                let n = 32 + next(300);
                let initial: Vec<_> = (0..n).map(|i| (i % (1 + k % 17)) as u32).collect();
                let refs: Vec<_> = (0..n)
                    .map(|i| {
                        let x = next(n);
                        [x, if i % 2 == 0 { x } else { next(n) }, if i % 5 == 0 { i } else { next(n) }]
                    })
                    .collect();
                completed += usize::from(check(par, initial, &refs));
            }
            assert!(completed > 0 && completed < 512);
        });
    }

    #[test]
    fn dense_run_stops_recording_and_requests_full_comparison() {
        let mut edges = Vec::new();
        for i in 1..=LIMIT + 8 {
            remember(&mut edges, 1, 0, CandidateId::from_usize_unchecked(i), CandidateId::from_usize_unchecked(0));
        }
        assert_eq!(edges.len(), LIMIT + 1);
        bald_test_support_par::par(|par| {
            let mut classes = [0, 0];
            assert!(!refine(
                par,
                &mut classes,
                vec![edges],
                |_, _| unreachable!(),
                |_, _, _| unreachable!(),
                |_, _, _| unreachable!()
            ));
            assert_eq!(classes, [0, 0]);
        });
    }
}
