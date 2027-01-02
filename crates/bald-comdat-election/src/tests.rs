use super::{ComdatGroup, Election, PROBES, Par, Relaxed};
use rayon::prelude::*;

fn with_pool(threads: usize, work: impl FnOnce(&Par) + Send) {
    let pool = rayon::ThreadPoolBuilder::new().num_threads(threads).build().unwrap();
    bald_test_support_par::install(&pool, work);
}

fn group(confirm: u64) -> ComdatGroup<'static> {
    ComdatGroup { confirm, comdat: true, sig_len: 1, ..ComdatGroup::default() }
}

#[test]
fn earlier_ordinal_displaces_the_first_arrival() {
    with_pool(1, |par| {
        let table = Election::new(par, 7).unwrap();
        for ordinal in [6, 3, 5, 2, 1, 4] {
            assert!(table.claim(group(0), ordinal));
        }
        assert!(table.claim(ComdatGroup { comdat: false, ..group(0) }, 0));
        let lost: Vec<_> = table.lost.iter().map(|flag| flag.load(Relaxed)).collect();
        assert_eq!(lost, [0, 0, 1, 1, 1, 1, 1]);
    });
}

#[test]
fn displaced_bit_length_and_shard_all_distinguish_signatures() {
    let keys = [
        group(0),
        group(1),
        ComdatGroup { sig_len: 2, ..group(0) },
        ComdatGroup { shard: 15, ..group(0) },
        ComdatGroup { sig_len: (1 << 27) - 1, shard: 15, ..group(u64::MAX) },
        group(1 << 52),
    ];
    with_pool(4, |par| {
        for _ in 0..16 {
            let count = 12_288;
            let table = Election::new(par, count).unwrap();
            assert!(par.into_iter(0..count).all(|n| {
                let i = count - 1 - n;
                table.claim(keys[i % keys.len()], i)
            }));
            for (i, flag) in table.lost.iter().enumerate() {
                assert_eq!(flag.load(Relaxed) != 0, i >= keys.len());
            }
        }
    });
}

#[test]
fn retries_the_whole_walk_for_an_unrepresentable_key_or_probe_chain() {
    with_pool(1, |par| {
        assert!(Election::new(par, 0).is_none());
        assert!(Election::new(par, u32::MAX as usize).is_none());
        let table = Election::new(par, PROBES + 2).unwrap();
        for i in 0..PROBES {
            assert!(table.claim(group((i as u64) << 32), i));
        }
        assert!(!table.claim(group((PROBES as u64) << 32), PROBES));
        assert!(!table.claim(ComdatGroup { sig_len: 1 << 27, ..group(7) }, PROBES + 1));
    });
}
