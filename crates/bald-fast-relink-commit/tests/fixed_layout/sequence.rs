// Keep the on-disk image and cache from the first commit. In particular,
// a failed second edit must leave that pair usable for another attempt.
#[test]
fn second_edit_uses_the_published_image_and_cache() {
    let dir = tempfile::tempdir().unwrap();
    let names = NameHashContext::default();
    let path = dir.path().join("image");
    let cache_path = dir.path().join("cache");
    for incremental in [true, false] {
        let old = Edit { code: 0, data: 0, symbol: false, addend: false };
        std::fs::write(&path, old.image()).unwrap();
        std::fs::write(&cache_path, cache::recorded(&old.object(), incremental, &names)).unwrap();
        let first = Edit { code: 1, data: 1, ..old };
        for (next, expected, accepted) in [
            (first, first, true),
            (Edit { symbol: true, ..old }, first, false),
            (Edit { addend: true, ..old }, first, false),
            (old, old, true),
        ] {
            assert_eq!(bald_test_support_par::par(|par| apply(par, &cache_path, &path, next.object())), accepted);
            assert_eq!(std::fs::read(&path).unwrap(), expected.image());
            assert!(std::fs::read(&cache_path).unwrap() == cache::recorded(&expected.object(), incremental, &names));
        }
    }
}
