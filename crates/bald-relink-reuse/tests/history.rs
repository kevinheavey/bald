use bald_env::CacheMode;
use bald_input_cache_state::{CacheHandles, open_for_output};
use bald_input_storage::LinkStorage;
use bald_relink_reuse::{ReuseStore, Session};
use std::sync::Arc;
use tempfile::TempDir;

/// The store as a link finds it, whose output is missing.
fn open(directory: &TempDir, store: ReuseStore) -> Arc<Session> {
    let storage = LinkStorage::new();
    let mode = CacheMode::Path(directory.path().join("cache"));
    let state = open_for_output(&storage, &mode, &directory.path().join("output"), 1, 1, 0, true).unwrap();
    Session::open_proven(CacheHandles::new(Some(&state)).commit().read(), store).unwrap()
}

/// Forty live results of 200 KB, twice what the history may take, and an
/// output smaller than any of them. Each link edits the next one.
#[test]
fn edits_never_evict_live_results_and_undone_ones_are_found() {
    const LIVE: usize = 40;
    const SIZE: usize = 200_000;
    let directory = tempfile::tempdir().unwrap();
    let mut versions = [0u8; LIVE];
    // Whether each result was reused.
    let link = |versions: &[u8; LIVE]| -> Vec<bool> {
        let session = open(&directory, ReuseStore::Scratch("live"));
        let reused = (0..LIVE).map(|index| {
            let mut key = [0; 16];
            key[..2].copy_from_slice(&[index as u8, versions[index]]);
            let mut result = vec![0; SIZE];
            let hit = session.reuse::<false>(key, &mut result);
            if !hit {
                session.record(key, &vec![versions[index]; SIZE]);
            }
            hit
        });
        let reused = reused.collect();
        session.save();
        reused
    };
    assert!(link(&versions).iter().all(|hit| !hit));
    for step in 0..3 * LIVE {
        let edited = step % LIVE;
        versions[edited] += 1;
        for (index, hit) in link(&versions).into_iter().enumerate() {
            assert_eq!(hit, index != edited, "step {step}, result {index}");
        }
    }
    // Edit one result, then another, and undo the first edit.
    versions[3] += 1;
    link(&versions);
    versions[30] += 1;
    link(&versions);
    versions[3] -= 1;
    assert!(link(&versions).iter().all(|&hit| hit));
    // The same once edits of one result alone have filled the history: the
    // others were last written long ago, but the link before used them.
    for _ in 0..2 * LIVE + 5 {
        versions[0] += 1;
        link(&versions);
    }
    versions[20] += 1;
    link(&versions);
    versions[10] += 1;
    link(&versions);
    versions[20] -= 1;
    assert!(link(&versions).iter().all(|&hit| hit));
    let bytes = std::fs::metadata(directory.path().join("cache.live-reuse")).unwrap().len() as usize;
    assert!(bytes < 7 * LIVE * SIZE, "{bytes}");
}

#[test]
fn stores_with_state_keep_records_no_link_looks_up() {
    for (store, state) in [(ReuseStore::Macho, false), (ReuseStore::Elf, true), (ReuseStore::Pe, true)] {
        let directory = tempfile::tempdir().unwrap();
        let full = open(&directory, store);
        full.record([255; 16], b"what the last full link chose");
        full.save();
        for patch in 0..8u8 {
            let session = open(&directory, store);
            session.record([patch; 16], &vec![patch; 1 << 20]);
            session.save();
        }
        assert_eq!(open(&directory, store).retained([255; 16]).is_some(), state, "{store:?}");
    }
}
