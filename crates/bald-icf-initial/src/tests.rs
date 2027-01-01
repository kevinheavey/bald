use super::partition;
use std::collections::BTreeMap;

#[test]
fn parallel_verification_and_collision_fallback_choose_earliest_members() {
    for threads in [1, 4, 8] {
        let pool = rayon::ThreadPoolBuilder::new().num_threads(threads).build().unwrap();
        for kind in 0..4 {
            let n = 20_123;
            let keys: Vec<_> = (0..n)
                .map(|i| match kind {
                    0 => 0,
                    1 => i,
                    2 => i % 127,
                    _ => (i * 131 + i / 37) % 4093,
                })
                .collect();
            let hash = |i: usize| match kind {
                0 | 2 => 7,
                1 => (keys[i] as u64).wrapping_mul(0x9e37_79b9_7f4a_7c15),
                _ => (keys[i] % 37) as u64,
            };
            let mut oracle = BTreeMap::new();
            let expected: Vec<_> =
                keys.iter().enumerate().map(|(i, &key)| *oracle.entry((hash(i), key)).or_insert(i as u32)).collect();
            let actual =
                bald_test_support_par::install(&pool, |par| partition(par, n, hash, |a, b| keys[a] == keys[b]));
            assert_eq!(actual.0, expected, "threads={threads} kind={kind}");
            assert_eq!(actual.1, oracle.len());
        }
    }
}

#[test]
fn opaque_records_remain_singletons_even_when_their_hashes_collide() {
    let n = 18_000;
    let equal = |a: usize, b: usize| a == b || (!a.is_multiple_of(43) && !b.is_multiple_of(43) && a % 17 == b % 17);
    let mut expected = Vec::with_capacity(n);
    let mut firsts = BTreeMap::new();
    for i in 0..n {
        let representative = if i.is_multiple_of(43) { i as u32 } else { *firsts.entry(i % 17).or_insert(i as u32) };
        expected.push(representative);
    }
    let pool = rayon::ThreadPoolBuilder::new().num_threads(4).build().unwrap();
    let actual = bald_test_support_par::install(&pool, |par| partition(par, n, |_| 0, equal));
    assert_eq!(actual.0, expected);
    assert_eq!(actual.1, firsts.len() + (0..n).filter(|i| i.is_multiple_of(43)).count());
}

#[test]
fn numeric_batches_cover_thresholds_and_partial_tails_once_in_input_order() {
    use std::sync::atomic::{AtomicU8, Ordering};
    for threads in [3, 5] {
        let pool = rayon::ThreadPoolBuilder::new().num_threads(threads).build().unwrap();
        for n in [16383, 16384, 16385, 20003] {
            let mut firsts = BTreeMap::new();
            let expected: Vec<u32> = (0..n).map(|i| *firsts.entry(i % 257).or_insert(i as u32)).collect();
            for initial in [false, true] {
                let visits: Vec<_> = (0..n).map(|_| AtomicU8::new(0)).collect();
                let hash = |i: usize| {
                    visits[i].fetch_add(1, Ordering::Relaxed);
                    (i as u64 % 257).wrapping_mul(0x9e37_79b9_7f4a_7c15)
                };
                let equal = |a: usize, b: usize| a % 257 == b % 257;
                let actual = bald_test_support_par::install(&pool, |_| {
                    if initial {
                        bald_test_support_par::par(|par| partition(par, n, hash, equal))
                    } else {
                        bald_test_support_par::par(|par| bald_icf_partition::partition(par, n, hash, equal))
                    }
                });
                assert_eq!(actual.0, expected, "threads={threads} n={n} initial={initial}");
                assert_eq!(actual.1, firsts.len());
                assert!(visits.iter().all(|v| v.load(Ordering::Relaxed) == 1));
            }
        }
    }
}

#[test]
fn full_probe_chains_and_failed_comparisons_keep_only_final_pairs() {
    // All hashes start in the same slot with the same step. Each hash
    // groups multiple unrelated keys, repeated across chunk boundaries.
    let pool = rayon::ThreadPoolBuilder::new().num_threads(6).build().unwrap();
    let n = 35_019;
    let key = |i: usize| i % 97;
    let hash = |i: usize| ((key(i) % 31) as u64) << 20;
    let (classes, saved) = bald_test_support_par::install(&pool, |par| {
        super::partition_with(par, n, hash, |a, b, records| {
            records.push((a, b));
            key(a) == key(b)
        })
    });
    let mut pairs: Vec<_> = saved.into_iter().flatten().collect();
    pairs.sort_unstable();
    assert_eq!(classes, (0..n).map(|i| key(i) as u32).collect::<Vec<_>>());
    assert_eq!(pairs, (97..n).map(|i| (i, key(i))).collect::<Vec<_>>());
}
