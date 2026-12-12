#![cfg(any(target_os = "linux", target_vendor = "apple"))]
use bald_input_cache_state::{CacheHandles, open_for_output};

#[test]
fn a_restore_is_remembered_only_by_the_link_that_made_it() {
    let dir = tempfile::tempdir().unwrap();
    let output = dir.path().join("out");
    let cache = dir.path().join("cache");
    std::fs::write(&output, b"the output as linked").unwrap();
    let storage = bald_input_storage::LinkStorage::new();
    let mode = bald_env::CacheMode::Path(cache.clone());
    let seed = open_for_output(&storage, &mode, &output, 1, 1, 0, false).unwrap();
    let handles = CacheHandles::new(Some(&seed));
    let finalized = bald_input_cache_state::finish_recording(handles.commit(), Vec::new()).unwrap();
    bald_test_support_par::par(|par| {
        bald_input_cache_store::persist_best_effort(par, finalized, true);
        bald_input_cache_store::finalize_output_best_effort(par, handles.commit());
    });
    // Persisting settles the output timestamp. Retain the settled file.
    bald_test_support_par::par(|par| bald_output_retain::retain(par, &output, &cache));
    std::fs::remove_file(&output).unwrap();

    let first = open_for_output(&storage, &mode, &output, 1, 1, 0, false).unwrap();
    let first = CacheHandles::new(Some(&first)).commit().read();
    assert!(!bald_output_retain::restored(first, &output));
    assert!(first.loaded().is_some());
    let other = dir.path().join("other");
    assert!(!bald_test_support_par::par(|par| bald_output_retain::restore_in_link(par, first, &other)));
    assert!(!other.exists());
    assert!(!bald_output_retain::restored(first, &output));
    assert!(bald_test_support_par::par(|par| bald_output_retain::restore_in_link(par, first, &output)));
    assert!(!bald_output_retain::restored(first, &other));
    assert!(bald_output_retain::restored(first, &output));

    // A later link in the same process must prove the output afresh.
    std::fs::write(&output, b"replacement").unwrap();
    let second = open_for_output(&storage, &mode, &output, 1, 1, 0, false).unwrap();
    let second = CacheHandles::new(Some(&second)).commit().read();
    assert!(!bald_output_retain::restored(second, &output));
}
