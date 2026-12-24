use bald_icf_partition::{partition, refine_classes};
use rustc_hash::FxHasher;
use std::hash::{Hash, Hasher};
use std::sync::atomic::{AtomicUsize, Ordering};

fn reference_fixpoint(
    mut classes: Vec<u32>,
    hash: impl Fn(usize, &[u32]) -> u64 + Sync,
    equal: impl Fn(usize, usize, &[u32]) -> bool + Sync,
) -> Vec<u32> {
    loop {
        let (next, _) = bald_test_support_par::par(|par| {
            partition(par, classes.len(), |i| hash(i, &classes), |a, b| equal(a, b, &classes))
        });
        if next == classes {
            return classes;
        }
        classes = next;
    }
}

#[test]
fn singleton_pruning_matches_full_refinement_with_cycles_and_collisions() {
    for seed in 0..32usize {
        let n = 256;
        let targets: Vec<_> = (0..n).map(|i| (i * 37 + seed * 11) % n).collect();
        let (initial, _) =
            bald_test_support_par::par(|par| partition(par, n, |i| (i % 7) as u64, |a, b| a % 7 == b % 7));
        // Deliberately force every hash to collide. Exact refinement must
        // still propagate changes through the graph and keep earliest IDs.
        let equal = |a: usize, b: usize, classes: &[u32]| {
            classes[a] == classes[b] && classes[targets[a]] == classes[targets[b]]
        };
        let mut reference = initial.clone();
        loop {
            let (next, _) = bald_test_support_par::par(|par| partition(par, n, |_| 0, |a, b| equal(a, b, &reference)));
            if next == reference {
                break;
            }
            reference = next;
        }
        assert_eq!(
            bald_test_support_par::par(|par| refine_classes(
                par,
                initial,
                |i| std::iter::once(targets[i]),
                |_, _| 0,
                equal
            )),
            reference
        );
    }
}

#[test]
fn large_refinement_matches_the_fixpoint() {
    // Large enough for parallel hashing and parallel scheduling.
    let n = 50_000;
    let targets: Vec<_> = (0..n).map(|i| (i * 7919 + 13) % n).collect();
    let (initial, _) = bald_test_support_par::par(|par| partition(par, n, |i| (i % 5) as u64, |a, b| a % 5 == b % 5));
    let equal =
        |a: usize, b: usize, classes: &[u32]| classes[a] == classes[b] && classes[targets[a]] == classes[targets[b]];
    let hash = |i: usize, classes: &[u32]| u64::from(classes[i]) << 32 | u64::from(classes[targets[i]]);
    let reference = reference_fixpoint(initial.clone(), hash, equal);
    assert_eq!(
        bald_test_support_par::par(|par| refine_classes(par, initial, |i| std::iter::once(targets[i]), hash, equal)),
        reference
    );
}

#[test]
fn dependency_worklist_reactivates_classes_after_delayed_splits() {
    // A split must travel through a long chain whose upstream classes were
    // unchanged in earlier rounds. A large disconnected class stays equal.
    let depth = 64;
    let n = 2 * depth + 512;
    let dependencies: Vec<Vec<usize>> =
        (0..n).map(|i| if i < 2 * (depth - 1) { vec![i + 2, i + 2] } else { vec![] }).collect();
    let initial: Vec<u32> =
        (0..n).map(|i| if i < 2 * depth { (i / 2 * 2) as u32 } else { (2 * depth) as u32 }).collect();
    let equal = |a: usize, b: usize, classes: &[u32]| {
        classes[a] == classes[b]
            && (a == 2 * depth - 1) == (b == 2 * depth - 1)
            && dependencies[a].iter().map(|&i| classes[i]).eq(dependencies[b].iter().map(|&i| classes[i]))
    };
    let mut reference = initial.clone();
    let mut full_visits = 0;
    loop {
        full_visits += n;
        let (next, _) = bald_test_support_par::par(|par| partition(par, n, |_| 0, |a, b| equal(a, b, &reference)));
        if next == reference {
            break;
        }
        reference = next;
    }
    let visits = AtomicUsize::new(0);
    let actual = bald_test_support_par::par(|par| {
        refine_classes(
            par,
            initial,
            |i| dependencies[i].iter().copied(),
            |_, _| {
                visits.fetch_add(1, Ordering::Relaxed);
                0
            },
            equal,
        )
    });
    assert_eq!(actual, reference);
    assert!(visits.load(Ordering::Relaxed) * 10 < full_visits);
}

#[test]
fn sharded_worklist_matches_full_graph_refinement() {
    for workers in [1, 4] {
        let pool = rayon::ThreadPoolBuilder::new().num_threads(workers).build().unwrap();
        bald_test_support_par::install(&pool, |_| {
            let n = 20000;
            let targets: Vec<_> = (0..n).map(|i| (i * 37 + i / 128) % n).collect();
            let initial: Vec<_> = (0..n).map(|i| (i % 128) as u32).collect();
            let signature = |i: usize, classes: &[u32]| (classes[i], classes[targets[i]], i.is_multiple_of(997));
            let hash = |i: usize, classes: &[u32]| {
                let mut h = FxHasher::default();
                signature(i, classes).hash(&mut h);
                h.finish()
            };
            let equal = |a: usize, b: usize, classes: &[u32]| signature(a, classes) == signature(b, classes);
            let reference = reference_fixpoint(initial.clone(), hash, equal);
            assert_eq!(
                bald_test_support_par::par(|par| refine_classes(
                    par,
                    initial,
                    |i| std::iter::once(targets[i]),
                    hash,
                    equal
                )),
                reference
            );
        });
    }
}

#[test]
fn first_refinement_can_finish_without_reverse_edges() {
    for unique in [false, true] {
        let expected: Vec<_> = (0..17).map(|i| if unique { i } else { 0 }).collect();
        assert_eq!(
            bald_test_support_par::par(|par| refine_classes(
                par,
                vec![0; 17],
                |_| -> std::iter::Empty<usize> { panic!("unnecessary dependency graph") },
                |i, _| {
                    assert!(unique && i != 0, "only new classes need hashing");
                    i as u64
                },
                |a, b, _| !unique || a == b,
            )),
            expected
        );
    }
}

#[test]
fn hash_collisions_do_not_fold_unequal_sections() {
    for n in [6, 16384] {
        let (classes, count) = bald_test_support_par::par(|par| partition(par, n, |_| 0, |a, b| a % 3 == b % 3));
        assert_eq!(classes, (0..n).map(|i| (i % 3) as u32).collect::<Vec<_>>());
        assert_eq!(count, 3);
    }
}
