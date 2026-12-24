use bald_call_graph_sort::{Edge, NodeId, cdsort};

fn edge(from: usize, to: usize, weight: u64) -> Edge {
    Edge::new(NodeId::try_from(from).unwrap(), NodeId::try_from(to).unwrap(), weight)
}

fn indices(order: Vec<NodeId>) -> Vec<usize> {
    order.into_iter().map(NodeId::index).collect()
}

fn chain(n: usize, reverse: bool, duplicates: usize) -> Vec<usize> {
    let sizes: Vec<_> = (0..n).map(|i| 16 + (i * 37 % 512) as u64).collect();
    let mut edges = Vec::new();
    for i in 1..n {
        for j in 0..duplicates {
            let (from, to) = if reverse { (i, i - 1) } else { (i - 1, i) };
            edges.push(edge(from, to, (i + j) as u64 + 1));
        }
    }
    indices(cdsort::sort(&sizes, &edges))
}

#[test]
fn forward_reverse_and_duplicate_chains_keep_call_order() {
    for duplicates in [1, 3] {
        assert_eq!(chain(2, false, duplicates), [0, 1]);
        assert_eq!(chain(17, false, duplicates), (0..17).collect::<Vec<_>>());
        assert_eq!(chain(17, true, duplicates), (0..17).rev().collect::<Vec<_>>());
        assert_eq!(chain(257, true, duplicates), (0..257).rev().collect::<Vec<_>>());
        // A long forward chain is cut into pieces (at most 128 sections
        // each); each keeps call order, and the pieces are emitted densest
        // first.
        let order = chain(257, false, duplicates);
        let starts: Vec<_> = order.windows(2).filter(|pair| pair[1] != pair[0] + 1).map(|pair| pair[1]).collect();
        assert_eq!((order[0], starts), (180, vec![97, 56, 14, 0]));
        let mut sorted = order;
        sorted.sort_unstable();
        assert_eq!(sorted, (0..257).collect::<Vec<_>>());
    }
}

#[test]
fn self_only_profiles_preserve_first_encounter_order_and_ignore_zero_edges() {
    let sizes = [1, 1, u64::MAX, 1, 1, 17, 1, 0];
    let edges = [edge(7, 7, 100), edge(0, 1, 0), edge(2, 2, 9), edge(7, 7, 1), edge(5, 5, 50), edge(2, 2, 3)];
    assert_eq!(indices(cdsort::sort(&sizes, &edges)), [7, 2, 5]);
}

#[test]
fn high_degree_reverse_and_duplicate_calls() {
    let n = 17;
    let sizes: Vec<_> = (0..n).map(|i| 1 + (i * 37 % 512) as u64).collect();
    let mut edges = Vec::new();
    for to in 1..n {
        for (from, to) in [(0, to), (to, 0), (to - 1, to), (0, to)] {
            edges.push(edge(from, to, (from + to) as u64 + 1));
        }
    }
    assert_eq!(indices(cdsort::sort(&sizes, &edges)), [7, 8, 6, 5, 4, 3, 2, 1, 15, 14, 0, 16, 13, 12, 11, 9, 10]);
}

/// A profile where a few functions have very many callers.
fn popular_callees(n: usize, calls: usize, mut seed: u64) -> (Vec<u64>, Vec<Edge>) {
    let mut random = |bound: usize| {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        (seed >> 16) as usize % bound
    };
    let sizes = (0..n).map(|_| random(300) as u64).collect();
    let edges = (0..calls)
        .map(|_| {
            let most = 1 + random(n);
            let bound = 1 + random(most);
            edge(random(n), random(bound), random(9) as u64)
        })
        .collect();
    (sizes, edges)
}

#[test]
fn popular_callees_keep_their_order() {
    let digest = (1..=200).fold(0u64, |digest, seed| {
        let n = 2 + seed as usize * 7 % 300;
        let (sizes, edges) = popular_callees(n, n * 4, seed);
        indices(cdsort::sort(&sizes, &edges))
            .into_iter()
            .fold(digest, |digest, node| digest.wrapping_mul(0x100_0000_01b3) ^ node as u64)
    });
    assert_eq!(digest, 0x9bf2_08d8_2930_30e5);
}

/// Very slow when a merge searches or shifts a hub's list once per edge.
#[test]
fn a_function_with_very_many_callers() {
    let n = 60_000;
    let sizes = vec![64; n];
    for reverse in [false, true] {
        let edges: Vec<_> = (1..n).map(|i| if reverse { edge(0, i, i as u64) } else { edge(i, 0, i as u64) }).collect();
        let mut order = indices(cdsort::sort(&sizes, &edges));
        order.sort_unstable();
        assert!(order.into_iter().eq(0..n));
    }
}
