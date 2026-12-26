//! A patch of an output that bald keeps a copy of beside the relink cache.
//! On Windows the copy is a hard link, so the output has two names, and a
//! third where cargo uplifted it.

use bald_input_cache_state::{CacheHandles, mark_output_restored, open_for_output};
use bald_output_retain::{path_beside, retain};

#[test]
fn a_kept_copy_does_not_stop_a_patch() {
    // Only Windows has the uplift share the file of a restored output.
    for uplifted in [false, true] {
        if uplifted && !cfg!(windows) {
            continue;
        }
        let dir = tempfile::tempdir().unwrap();
        std::fs::create_dir(dir.path().join("deps")).unwrap();
        let output = dir.path().join("deps/app.wasm");
        std::fs::write(&output, b"\0asm-old-bytes").unwrap();
        #[cfg(unix)]
        std::fs::set_permissions(
            &output,
            std::os::unix::fs::PermissionsExt::from_mode(bald_output_stage::output_mode(true)),
        )
        .unwrap();
        let cache = dir.path().join("cache");
        let storage = bald_input_storage::LinkStorage::new();
        let mode = bald_env::CacheMode::Path(cache.clone());
        let session = open_for_output(&storage, &mode, &output, 1, 1, 1, false).unwrap();
        let commit = CacheHandles::new(Some(&session)).commit();
        bald_test_support_par::par(|par| retain(par, &output, &cache));
        assert!(path_beside(&cache).exists() || !cfg!(any(windows, target_os = "linux")));
        if uplifted {
            std::fs::hard_link(&output, dir.path().join("app.wasm")).unwrap();
            mark_output_restored(commit.read());
        }
        let file = std::fs::OpenOptions::new().read(true).write(true).open(&output).unwrap();
        let writes = [(5, b"new".to_vec())];
        bald_test_support_par::par(|par| bald_wasm_incr::write_staged(par, commit, &output, file, &writes, 14))
            .unwrap();
        assert_eq!(std::fs::read(&output).unwrap(), b"\0asm-new-bytes", "uplifted: {uplifted}");
    }
}
