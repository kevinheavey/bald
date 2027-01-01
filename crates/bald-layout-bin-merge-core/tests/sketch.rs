use bald_cardinality::Cardinality;
use bald_layout_bin_merge_core::sketch::{ScanSketches, sampled_capacity};
use bald_layout_bin_merge_core::{LARGE_MERGE_SHARDS, shard_of};

#[test]
fn sketches_match_per_shard_samples() {
    let sketches = ScanSketches::default();
    let names: [&[u8]; 2] = [b".debug_str", b".rodata.str1.1"];
    let mut expected = vec![vec![Cardinality::default(); LARGE_MERGE_SHARDS]; 2];
    for value in 0..50_000u64 {
        let hash = value.wrapping_mul(0x9e37_79b9_7f4a_7c15);
        let slot = sketches.slot(names[value as usize % 2]).unwrap();
        sketches.insert(slot, hash);
        if hash < 1 << 58 {
            expected[slot][shard_of::<LARGE_MERGE_SHARDS>(hash)].insert(hash);
        }
    }
    let estimates = sketches.estimates().unwrap();
    assert_eq!(estimates.len(), 2);
    for (slot, (name, shards)) in estimates.iter().enumerate() {
        assert_eq!(*name, names[slot]);
        for (got, want) in shards.iter().zip(&expected[slot]) {
            assert_eq!(got.capacity(), want.capacity());
        }
    }
    sketches.mark_incomplete();
    assert!(sketches.estimates().is_none());
}

#[test]
fn scale_only_the_reservation_and_bound_outliers() {
    let sketches = ScanSketches::default();
    let slot = sketches.slot(b".debug_str").unwrap();
    let read = || sketches.estimates().unwrap()[slot].1[0].clone();
    sketches.insert(slot, 1 << 58);
    assert_eq!(sampled_capacity(&read(), 1 << 20), 0);
    // Same shard and sample decision for every copy of a string.
    for _ in 0..10_000 {
        sketches.insert(slot, 1);
    }
    let mut one = Cardinality::default();
    one.insert(1);
    assert_eq!(sampled_capacity(&read(), 1 << 20), 64 * one.capacity());
    assert_eq!(sampled_capacity(&read(), 3 * LARGE_MERGE_SHARDS), 3);
}
