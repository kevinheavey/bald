use bald_icf_partition::refine_classes;
use rayon::ThreadPoolBuilder;
use std::collections::BTreeMap;
use std::sync::atomic::{AtomicUsize, Ordering};

fn reference(initial: &[u32], dependencies: &[Vec<usize>]) -> Vec<u32> {
    let mut classes = initial.to_vec();
    loop {
        let mut groups = BTreeMap::new();
        let next: Vec<u32> = (0..classes.len())
            .map(|node| {
                let signature: Vec<u32> = dependencies[node].iter().map(|&to| classes[to]).collect();
                *groups.entry((classes[node], signature)).or_insert(node as u32)
            })
            .collect();
        if next == classes {
            return next;
        }
        classes = next;
    }
}

fn run(initial: &[u32], dependencies: &[Vec<usize>], workers: usize, collide: bool) -> Vec<u32> {
    let calls: Vec<AtomicUsize> = (0..initial.len()).map(|_| AtomicUsize::new(0)).collect();
    bald_test_support_par::install(&ThreadPoolBuilder::new().num_threads(workers).build().unwrap(), |_| {
        bald_test_support_par::par(|par| {
            refine_classes(
                par,
                initial.to_vec(),
                |node| {
                    let mut targets = dependencies[node].clone();
                    // The API requires the dependency multiset, not iterator order.
                    if !calls[node].fetch_add(1, Ordering::Relaxed).is_multiple_of(2) {
                        targets.reverse();
                    }
                    targets.into_iter()
                },
                |node, classes| {
                    if collide {
                        return 0;
                    }
                    dependencies[node].iter().fold(classes[node] as u64, |hash, &to| {
                        hash.wrapping_mul(0x9e37_79b9_7f4a_7c15).wrapping_add(classes[to] as u64)
                    })
                },
                |a, b, classes| {
                    dependencies[a].len() == dependencies[b].len()
                        && dependencies[a].iter().zip(&dependencies[b]).all(|(&a, &b)| classes[a] == classes[b])
                },
            )
        })
    })
}

#[test]
fn admission_boundary_spills_and_reordered_edges_match_exact_reference() {
    for n in [(1 << 16) - 1, 1 << 16] {
        let mut initial: Vec<u32> = (0..n as u32).collect();
        let mut dependencies = vec![Vec::new(); n];
        initial[1] = 0;
        initial[3] = 2;
        dependencies[2] = vec![4, 4];
        dependencies[3] = vec![5, 5];
        for first in (6..22).step_by(2) {
            initial[first + 1] = first as u32;
            dependencies[first] = vec![first + 1; 3];
            dependencies[first + 1] = vec![first; 3];
        }
        for (node, target) in [(0, 2), (1, 3)] {
            dependencies[node] = [target, target].into_iter().chain(6..22).chain([target, target]).collect();
        }
        let expected = reference(&initial, &dependencies);
        for workers in [1, 4] {
            assert_eq!(run(&initial, &dependencies, workers, true), expected, "nodes={n}, workers={workers}");
        }
    }
}

#[test]
fn duplicate_heavy_parallel_changes_keep_earliest_representatives() {
    let pairs = 1 << 14;
    let n = 6 * pairs + 2;
    let mut initial: Vec<u32> = (0..n as u32).collect();
    let mut dependencies = vec![Vec::new(); n];
    for layer in 0..3 {
        for pair in 0..pairs {
            let first = layer * 2 * pairs + 2 * pair;
            initial[first + 1] = first as u32;
            for side in 0..2 {
                let target = if layer == 2 { n - 2 + side } else { (layer + 1) * 2 * pairs + 2 * pair + side };
                dependencies[first + side] = vec![target; 24];
            }
        }
    }
    let expected: Vec<u32> = (0..n as u32).collect();
    for workers in [1, 4] {
        assert_eq!(run(&initial, &dependencies, workers, false), expected, "workers={workers}");
    }
}

#[test]
fn newly_split_representatives_reach_callers_across_sparse_and_dense_chunks() {
    // One pair splits immediately. Its second member is now a representative,
    // yet the caller that named it still needs to see that first change.
    // The change then travels through a dense chunk and back to a sparse one.
    let pairs = 8192usize;
    let mut initial: Vec<_> = (0..pairs).map(|i| (i & !1) as u32).collect();
    initial.extend([pairs as u32, pairs as u32 + 1]);
    let mut dependencies = vec![Vec::new(); initial.len()];
    for (node, targets) in dependencies.iter_mut().enumerate().take(4096).skip(2048) {
        *targets = vec![node | 1; 12];
    }
    for (caller, callee) in [(0, 2048), (2048, 4096), (4096, pairs - 2), (pairs - 2, pairs)] {
        for side in 0..2 {
            dependencies[caller + side].push(callee + side);
        }
    }
    let expected = reference(&initial, &dependencies);
    assert_eq!(expected[1], 1);
    assert_eq!(expected[3], 2);
    for workers in [1, 4] {
        for collide in [false, true] {
            assert_eq!(run(&initial, &dependencies, workers, collide), expected);
        }
    }
}

#[test]
fn changing_leaders_do_not_disturb_permanent_matches() {
    // 0 and 1 reference the same target, which itself splits away from 6.
    // 2, 3 and 4 leave together, then 4 leaves the new leader 2.
    // The last difference is visible only after the split of 9 and 10.
    let initial = [0, 0, 0, 0, 0, 5, 6, 6, 6, 9, 9, 11, 12];
    let edges = [
        vec![7, 7],
        vec![7, 7],
        vec![6, 6],
        vec![6, 6],
        vec![8, 8],
        vec![],
        vec![9],
        vec![5],
        vec![10],
        vec![11],
        vec![12],
        vec![],
        vec![],
    ];
    let expected = reference(&initial, &edges);
    assert_eq!(expected, [0, 0, 2, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12]);
    for workers in [1, 4] {
        let pool = ThreadPoolBuilder::new().num_threads(workers).build().unwrap();
        let visits = AtomicUsize::new(0);
        let result = bald_test_support_par::install(&pool, |par| {
            bald_icf_partition::refine_ordered(
                par,
                initial.to_vec(),
                |node| edges[node].iter().copied(),
                |_, _| 0,
                |a, b, classes| {
                    if a == 1 || b == 1 {
                        visits.fetch_add(1, Ordering::Relaxed);
                    }
                    edges[a].iter().map(|&i| classes[i]).eq(edges[b].iter().map(|&i| classes[i]))
                },
            )
        });
        assert_eq!(result, expected);
        assert_eq!(visits.load(Ordering::Relaxed), 0);
    }
}

#[test]
fn ordered_targets_match_full_refinement_through_cycles_and_splits() {
    for workers in [1, 4] {
        let pool = ThreadPoolBuilder::new().num_threads(workers).build().unwrap();
        bald_test_support_par::install(&pool, |par| {
            for seed in 0..128 {
                let mut state = seed as u64 + 1;
                let mut random = |bound| {
                    state = state.wrapping_mul(6364136223846793005).wrapping_add(1);
                    (state >> 32) as usize % bound
                };
                let n = 192;
                let width = 2 + random(15);
                let initial: Vec<_> = (0..n).map(|i| (i / width * width) as u32).collect();
                let mut edges = vec![Vec::new(); n];
                for row in (0..n).step_by(width) {
                    let template: Vec<_> = (0..random(6)).map(|_| random(n)).collect();
                    for targets in &mut edges[row..(row + width).min(n)] {
                        targets.clone_from(&template);
                        for target in &mut *targets {
                            if random(3) == 0 {
                                *target = (initial[*target] as usize + random(width)).min(n - 1);
                            }
                        }
                        if !targets.is_empty() && random(7) == 0 {
                            targets[0] = random(n);
                        }
                    }
                }
                let expected = reference(&initial, &edges);
                let actual = bald_icf_partition::refine_ordered(
                    par,
                    initial,
                    |node| edges[node].iter().copied(),
                    |_, _| 0,
                    |a, b, classes| edges[a].iter().map(|&i| classes[i]).eq(edges[b].iter().map(|&i| classes[i])),
                );
                assert_eq!(actual, expected, "seed={seed}, workers={workers}");
            }
        });
    }
}

#[test]
fn recursive_pairs_with_no_external_difference_need_no_reverse_edges() {
    // A pair calling itself and each other, as well as a moving target.
    // The neighbouring chain has a real external difference. It must
    // split even though all its layers also have these recursive calls.
    let depth = 48;
    let mut initial: Vec<_> = (0..2 * depth + 2).map(|i| (i & !1) as u32).collect();
    let end = initial.len();
    initial.extend([end as u32, end as u32 + 1]);
    let mut edges = vec![Vec::new(); initial.len()];
    edges[0] = vec![0, 1, 3];
    edges[1] = vec![1, 0, 3];
    for (i, edge) in edges.iter_mut().enumerate().take(end).skip(2) {
        *edge = vec![i, i ^ 1, i + 2];
    }
    let expected = reference(&initial, &edges);
    assert_eq!(expected[1], 0);
    assert_eq!(expected[3], 3);
    let reads = AtomicUsize::new(0);
    let result = bald_test_support_par::par(|par| {
        bald_icf_partition::refine_ordered(
            par,
            initial,
            |node| {
                if node < 2 {
                    reads.fetch_add(1, Ordering::Relaxed);
                }
                // A static relocation after the calls must
                // stay out of the graph, including on the long chain.
                edges[node].iter().copied().map(Some).chain([None])
            },
            |_, _| 0,
            |a, b, classes| edges[a].iter().map(|&i| classes[i]).eq(edges[b].iter().map(|&i| classes[i])),
        )
    });
    assert_eq!(result, expected);
    assert_eq!(reads.load(Ordering::Relaxed), 2, "only the initial check of target identities");
}

#[test]
fn identical_records_skip_decoding_and_different_records_can_agree() {
    // A shared word, two different records for the same candidate,
    // then two static records with different pool indices.
    let slots = [[0, 1, 2], [0, 3, 4]];
    let result = bald_test_support_par::par(|par| {
        bald_icf_partition::refine_ordered_by(
            par,
            vec![0, 0],
            |i| slots[i].into_iter(),
            |a, b| a == b,
            |slot| match slot {
                0 => panic!("unnecessary target decode"),
                1 | 3 => Some(1),
                _ => None,
            },
            |_, _| panic!("no split"),
            |_, _, _| panic!("all targets permanently agree"),
        )
    });
    assert_eq!(result, [0, 0]);
}

#[test]
fn a_shared_prefix_cannot_hide_an_extra_slot() {
    // Both iterators give the same bounds. Filtering out the padding
    // leaves one of them with an extra target beyond the zipped prefix.
    let rows = [[Some(2), None], [Some(2), Some(3)], [None; 2], [None; 2]];
    let targets = |i: usize| rows[i].into_iter().flatten();
    assert_eq!(targets(0).size_hint(), targets(1).size_hint());
    let result = bald_test_support_par::par(|par| {
        bald_icf_partition::refine_ordered(
            par,
            vec![0, 0, 2, 3],
            targets,
            |_, _| 0,
            |a, b, ids| targets(a).map(|i| ids[i]).eq(targets(b).map(|i| ids[i])),
        )
    });
    assert_eq!(result, [0, 1, 2, 3]);
}

#[test]
fn interleaved_departures_keep_the_first_member_of_each_new_class() {
    bald_test_support_par::par(|par| {
        // Adjacent departures all come from different classes, but
        // the first and third must stay together, as must the other two.
        let mut classes = [0, 1, 0, 1, 0, 1];
        let changed = bald_icf_partition::split_classes(par, &mut classes, |_, _| 0, |a, b, _| (a < 2) == (b < 2));
        assert_eq!(changed, [2, 3, 4, 5]);
        assert_eq!(classes, [0, 1, 2, 3, 2, 3]);
        // Now each class loses only one member, in leader order.
        let changed =
            bald_icf_partition::split_classes(par, &mut classes, |_, _| panic!("no grouping needed"), |a, b, _| a == b);
        assert_eq!(changed, [4, 5]);
        assert_eq!(classes, [0, 1, 2, 3, 4, 5]);
    });
}

/// Every partition named by its earliest members. The next node can
/// start a class or join any existing leader.
fn partitions(prefix: &mut Vec<u32>, n: usize, out: &mut Vec<Vec<u32>>) {
    let node = prefix.len();
    if node == n {
        out.push(prefix.clone());
        return;
    }
    for first in 0..=node {
        if first == node || prefix[first] == first as u32 {
            prefix.push(first as u32);
            partitions(prefix, n, out);
            prefix.pop();
        }
    }
}

fn check_ordered_graphs(shapes: &[(usize, usize)]) -> usize {
    let pool = ThreadPoolBuilder::new().num_threads(1).build().unwrap();
    let mut checked = 0;
    bald_test_support_par::install(&pool, |par| {
        for &(n, max_targets) in shapes {
            let mut initial = Vec::new();
            partitions(&mut Vec::new(), n, &mut initial);
            let mut rows = vec![Vec::new()];
            for a in 0..n {
                rows.push(vec![a]);
                if max_targets == 2 {
                    rows.extend((0..n).map(|b| vec![a, b]));
                }
            }
            let mut edges = vec![Vec::new(); n];
            for mut code in 0..rows.len().pow(n as u32) {
                for row in &mut edges {
                    row.clone_from(&rows[code % rows.len()]);
                    code /= rows.len();
                }
                for classes in &initial {
                    let result = bald_icf_partition::refine_ordered(
                        par,
                        classes.clone(),
                        |i| edges[i].iter().copied(),
                        |_, _| 0,
                        |a, b, ids| edges[a].iter().map(|&i| ids[i]).eq(edges[b].iter().map(|&i| ids[i])),
                    );
                    assert_eq!(result, reference(classes, &edges), "{classes:?} {edges:?}");
                    checked += 1;
                }
            }
        }
    });
    checked
}

#[test]
fn small_ordered_graphs_match_full_refinement() {
    assert_eq!(check_ordered_graphs(&[(3, 2), (4, 1)]), 20_360);
}

#[test]
#[ignore = "exhaustive comparison of 27,204,314 graph and partition pairs"]
fn every_small_ordered_graph_matches_full_refinement() {
    assert_eq!(check_ordered_graphs(&[(4, 2), (5, 1), (6, 1)]), 27_204_314);
}
