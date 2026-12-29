use bald_performance_policy::merge::PRODUCTION;

#[test]
fn small_scans_only_sample_when_the_hash_could_be_used() {
    for size in [0, (1 << 20) - 1, 6 << 20, u64::MAX] {
        assert!(!PRODUCTION.second_hash_for_small(size, || unreachable!()));
    }
    for size in [1 << 20, (6 << 20) - 1] {
        assert!(!PRODUCTION.second_hash_for_small(size, || 0));
        assert!(!PRODUCTION.second_hash_for_small(size, || 65_535));
        assert_eq!(PRODUCTION.second_hash_for_small(size, || 65_536), cfg!(target_arch = "x86_64"));
    }
}
