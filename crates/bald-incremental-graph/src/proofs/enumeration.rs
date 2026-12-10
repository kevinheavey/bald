//! Compare the production updater with fresh reachability for every pair
//! of graphs. Build each snapshot and input once, outside the pair loop.
use super::{Graph, closure};
use crate::{Id, Node, update_indexed};
use rustc_hash::FxHashSet;

struct Input {
    ids: Vec<Id>,
    indices: FxHashSet<Id>,
    edges: Vec<Vec<usize>>,
    roots: Vec<bool>,
    expected: Vec<bool>,
}

fn graphs(count: usize) -> Vec<Graph> {
    let mut graphs = Vec::new();
    for present in 0..1u8 << count {
        let subsets = (0..=present).filter(|bits| bits & !present == 0);
        for roots in subsets.clone() {
            for a in subsets.clone().filter(|&a| a == 0 || present & 1 != 0) {
                for b in subsets.clone().filter(|&b| b == 0 || present & 2 != 0) {
                    for c in subsets.clone().filter(|&c| c == 0 || present & 4 != 0) {
                        graphs.push(Graph::new(present, roots, [a, b, c]));
                    }
                }
            }
        }
    }
    graphs
}

fn check(count: usize, orders: &[[usize; 3]]) {
    let graphs = graphs(count);
    let previous: Vec<Vec<Node>> = graphs
        .iter()
        .map(|graph| {
            let live = closure(graph.roots, graph.edges);
            (0..count)
                .filter(|i| graph.present & (1 << i) != 0)
                .map(|i| Node {
                    id: [i as u8; 16],
                    edges: (0..count).filter(|j| graph.edges[i] & (1 << j) != 0).map(|j| [j as u8; 16]).collect(),
                    root: graph.roots & (1 << i) != 0,
                    live: live & (1 << i) != 0,
                })
                .collect()
        })
        .collect();
    for order in orders {
        let current: Vec<_> = graphs
            .iter()
            .map(|g| {
                let order: Vec<_> = order.iter().copied().filter(|&i| g.present & (1 << i) != 0).collect();
                let ids: Vec<_> = order.iter().map(|&i| [i as u8; 16]).collect();
                let live = closure(g.roots, g.edges);
                Input {
                    indices: ids.iter().copied().collect(),
                    ids,
                    roots: order.iter().map(|&i| g.roots & (1 << i) != 0).collect(),
                    edges: order
                        .iter()
                        .map(|&i| (0..order.len()).filter(|&j| g.edges[i] & (1 << order[j]) != 0).collect())
                        .collect(),
                    expected: order.iter().map(|&i| live & (1 << i) != 0).collect(),
                }
            })
            .collect();
        for (generation, old) in previous.iter().enumerate() {
            for (edit, new) in current.iter().enumerate() {
                let (nodes, _) = update_indexed(old, &new.ids, &new.edges, &new.roots, &new.indices);
                core::assert!(
                    nodes.iter().map(|n| &n.live).eq(&new.expected),
                    "old={generation} new={edit} order={order:?}"
                );
            }
        }
    }
}

#[test]
fn all_two_node_updates() {
    check(2, &[[0, 1, 2], [1, 0, 2]]);
}

#[test]
#[ignore = "exhaustive three-node verification; run in release mode"]
fn all_three_node_updates() {
    check(3, &[[0, 1, 2], [0, 2, 1], [1, 0, 2], [1, 2, 0], [2, 0, 1], [2, 1, 0]]);
}
