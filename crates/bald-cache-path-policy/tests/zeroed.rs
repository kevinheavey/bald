use bald_cache_path_policy::CachePaths;
use bald_env::CacheMode;

/// After a power loss a cache may be zeros. Bald's records beside it tell it
/// from a user's file, and nothing but zeros is ever replaced.
#[test]
fn only_a_zeroed_file_with_bald_records_beside_it_counts_as_a_cache() {
    let temp = tempfile::tempdir().unwrap();
    let base = temp.path().join("state");
    let check = |bytes: &[u8]| {
        std::fs::write(&base, bytes).unwrap();
        CachePaths::explicit(&CacheMode::Path(base.clone())).unwrap().check_base().is_ok()
    };
    let zeros = vec![0; 200_000];
    let mut tail = zeros.clone();
    tail[199_999] = 1;
    assert!(!check(&zeros));
    let record = temp.path().join("state.elf-room");
    std::fs::write(&record, b"a user's notes").unwrap();
    assert!(!check(&zeros));
    std::fs::write(&record, b"BALDROOM and more").unwrap();
    assert!(check(&zeros));
    assert!(!check(&tail));
    assert!(!check(b"a user's notes"));
    assert!(!check(b"\0\0\0"));
}
