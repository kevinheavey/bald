use bald_icf_partition::{refine_classes, refine_ordered};
use std::collections::HashMap;

/// Refine `initial`, where nodes of a class are equal while their `targets` are.
fn refine(targets: &[Vec<usize>], initial: Vec<u32>) -> Vec<u32> {
    bald_test_support_par::par(|par| {
        let edges = |node: usize| targets[node].iter().copied();
        let hash = |node: usize, classes: &[u32]| {
            targets[node].iter().fold(u64::from(classes[node]), |hash, &to| {
                (hash ^ u64::from(classes[to])).wrapping_mul(0x9e37_79b9_7f4a_7c15).rotate_left(23)
            })
        };
        let equal = |a: usize, b: usize, classes: &[u32]| {
            targets[a].len() == targets[b].len()
                && targets[a].iter().zip(&targets[b]).all(|(&a, &b)| classes[a] == classes[b])
        };
        let general = refine_classes(par, initial.clone(), edges, hash, equal);
        // The two paths can build different reverse graphs before the
        // long-chain fallback. Both must preserve the earliest IDs.
        assert_eq!(refine_ordered(par, initial, edges, hash, equal), general);
        general
    })
}

fn reference(targets: &[Vec<usize>], mut classes: Vec<u32>) -> Vec<u32> {
    loop {
        let mut seen = HashMap::new();
        let next: Vec<u32> = (0..classes.len())
            .map(|node| {
                let signature: Vec<u32> = targets[node].iter().map(|&to| classes[to]).collect();
                *seen.entry((classes[node], signature)).or_insert(node as u32)
            })
            .collect();
        if next == classes {
            return next;
        }
        classes = next;
    }
}

#[test]
fn slow_splits_reach_the_reference_partition() {
    for seed in 0..200usize {
        let mut state = seed as u64 * 2 + 1;
        let mut random = |bound: usize| {
            state = state.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            (state >> 33) as usize % bound
        };
        // Chains and cycles in a shuffled node order, some with equal tails.
        let mut order: Vec<usize> = (0..300).collect();
        for at in (1..order.len()).rev() {
            order.swap(at, random(at + 1));
        }
        let mut targets = vec![Vec::new(); order.len()];
        let mut rest = &order[..];
        while !rest.is_empty() {
            let (chain, next) = rest.split_at((1 + random(120)).min(rest.len()));
            rest = next;
            for pair in chain.windows(2) {
                targets[pair[0]].push(pair[1]);
            }
            let last = chain[chain.len() - 1];
            match random(4) {
                0 => {}
                1 => targets[last].push(chain[0]),
                2 => targets[last].push(chain[random(chain.len())]),
                _ => targets[last].extend([chain[0], last]),
            }
            if random(3) == 0 {
                targets[chain[0]].push(order[random(order.len())]);
            }
        }
        // One coarse class, or two, named by their earliest members.
        let split = |node: usize| seed % 2 == 1 && node % 50 == 7;
        let initial: Vec<u32> = (0..targets.len()).map(|node| if split(node) { 7 } else { 0 }).collect();
        let expected = reference(&targets, initial.clone());
        assert_eq!(refine(&targets, initial), expected, "seed {seed}");
    }
}

#[test]
fn a_long_chain_and_its_copy_fold_pairwise() {
    // Rescanning the class would compare 10^10 members.
    let n = 200_000;
    let mut targets: Vec<Vec<usize>> = (0..n).map(|node| vec![node + 2]).collect();
    targets[n - 2] = Vec::new();
    targets[n - 1] = Vec::new();
    let expected: Vec<u32> = (0..n as u32).map(|node| node & !1).collect();
    assert_eq!(refine(&targets, vec![0; n]), expected);
}

#[test]
fn a_new_singleton_reaches_the_class_through_its_leader() {
    // At each level only the leader calls the node that just left.
    // The pending caller sees no change in its own target. Go past
    // the switch from scans to reverse edges.
    let end = 2 * 16;
    let mut targets = vec![Vec::new(); end + 2];
    let expected: Vec<u32> = (0..targets.len() as u32).collect();
    let mut initial = expected.clone();
    for first in (0..end).step_by(2) {
        initial[first + 1] = first as u32;
        targets[first] = vec![first + 3];
        targets[first + 1] = vec![first + 2];
    }
    assert_eq!(reference(&targets, initial.clone()), expected);
    assert_eq!(refine(&targets, initial), expected);
}
