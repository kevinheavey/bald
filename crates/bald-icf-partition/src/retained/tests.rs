use bald_input_cache_state::{CacheHandles, open_for_output};
use bald_input_storage::LinkStorage;
use bald_relink_reuse::Session;
#[test]
fn retained_refinement_matches_fresh_after_edits_with_colliding_hashes() {
    let tmp = tempfile::tempdir().unwrap();
    let storage = LinkStorage::new();
    let mode = bald_env::CacheMode::Path(tmp.path().join("cache"));
    let cache = open_for_output(&storage, &mode, &tmp.path().join("out"), 1, 1, 1, true).unwrap();
    let read = CacheHandles::new(Some(&cache)).commit().read();
    let initial = vec![0, 0, 2, 2, 4, 4, 6];
    let mut seed = 17u64;
    for step in 0..100 {
        let mut targets = vec![0, 0, 2, 2, 4, 4, 0];
        if step % 3 != 0 {
            seed ^= seed << 13;
            seed ^= seed >> 7;
            seed ^= seed << 17;
            targets[step % 6] = seed as usize % 6;
        }
        let equal = |a: usize, b: usize, classes: &[u32]| {
            classes[a] == classes[b] && classes[targets[a]] == classes[targets[b]]
        };
        let expected = bald_test_support_par::par(|par| {
            crate::refine_classes(par, initial.clone(), |i| std::iter::once(targets[i]), |_, _| 0, equal)
        });
        let session = Session::open_proven(read, bald_relink_reuse::ReuseStore::Scratch("test-icf")).unwrap();
        let actual = bald_test_support_par::par(|par| {
            super::refine_pe_components(
                par,
                initial.clone(),
                |i| std::iter::once(targets[i]),
                |_, _| 0,
                equal,
                Some(&session),
            )
        });
        assert_eq!(actual, expected, "step {step}: {targets:?}");
        session.save();
    }
}

#[test]
fn stable_partitions_skip_storage_and_deep_chains_reuse_classes() {
    use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};
    let directory = tempfile::tempdir().unwrap();
    let storage = LinkStorage::new();
    let cache = open_for_output(
        &storage,
        &bald_env::CacheMode::Path(directory.path().join("cache")),
        &directory.path().join("out"),
        1,
        1,
        1,
        true,
    )
    .unwrap();
    let read = CacheHandles::new(Some(&cache)).commit().read();
    let calls = AtomicUsize::new(0);
    let open = || Session::open_proven(read, bald_relink_reuse::ReuseStore::Scratch("component-key")).unwrap();
    let session = open();
    let stable = bald_test_support_par::par(|par| {
        super::refine_pe_components(
            par,
            vec![0, 0],
            |_| -> std::iter::Empty<usize> { panic!("stable classes need no edges") },
            |_, _| 0,
            |_, _, _| true,
            Some(&session),
        )
    });
    assert_eq!(stable, [0, 0]);
    session.save_current();
    drop(session);
    let session = open();
    assert!(!session.warm);

    // Two interleaved chains with distinct leaves. Each pass distinguishes
    // another pair of parents until every node has its own class.
    let run = |session: &Session| {
        let mut initial = vec![0; 64];
        initial.extend([64, 65]);
        let target = |i: usize| if i < 64 { i + 2 } else { i };
        bald_test_support_par::par(|par| {
            super::refine_pe_components(
                par,
                initial,
                |i| std::iter::once(target(i)),
                |_, _| 0,
                |a, b, classes| {
                    calls.fetch_add(1, Relaxed);
                    classes[target(a)] == classes[target(b)]
                },
                Some(session),
            )
        })
    };
    let expected: Vec<_> = (0..66).collect();
    assert_eq!(run(&session), expected);
    let cold = calls.swap(0, Relaxed);
    session.save_current();
    drop(session);
    let session = open();
    assert!(session.warm);
    assert_eq!(run(&session), expected);
    assert!(calls.load(Relaxed) < cold, "cached components must skip final equality work");
}

#[test]
fn reject_invalid_local_representatives() {
    let valid = |classes: &[[usize; 1]]| super::valid_classes(classes, &[1, 2, 3, 4], &[0, 1, 1, 1, 4]);
    assert!(valid(&[[0], [0], [2], [3]]));
    assert!(!valid(&[[0]]));
    assert!(!valid(&[[0], [2], [2], [3]]));
    assert!(!valid(&[[0], [0], [1], [3]]));
    assert!(!valid(&[[0], [0], [0], [0]]));
    assert!(!valid(&[[0], [1], [2], [usize::MAX]]));
}
