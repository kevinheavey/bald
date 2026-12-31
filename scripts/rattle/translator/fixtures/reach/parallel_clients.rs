//! Clients of the real sort and ELF replacement libraries. Check each
//! element and each demand, including work performed in later rounds.
use bald_bucket_sort::{sort_by_position, sort_slice_by_key, stable_sort_slice_by_key};
use bald_elf_replace_settle::{Kept, settle};
use bald_par::Par;
use rayon::ThreadPoolBuilder;
use std::cell::Cell;
use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};

const ITEMS: usize = 1 << 18;
const OBJECTS: usize = 256;

fn sort(par: &Par, workers: usize) {
    let count = AtomicUsize::new(0);
    let mut words: Vec<usize> = (0..ITEMS).map(|i| (40503 * i + 7) & (ITEMS - 1)).collect();
    sort_by_position(par, &mut words, |i| {
        count.fetch_add(1, Relaxed);
        *i as u64
    });
    // One worker counts, computes bounds and scatters. With more
    // workers only the sample and the cached decisions read the key.
    let expected = if workers == 1 { 3 * ITEMS } else { ITEMS + 8 * (ITEMS >> 10) };
    assert_eq!(count.load(Relaxed), expected);
    for i in 0..ITEMS {
        assert_eq!(words[i], i);
    }
    sort_slice_by_key(par, &mut words, |i| u64::MAX - *i as u64);
    for i in 0..ITEMS {
        assert_eq!(words[i], ITEMS - 1 - i);
    }

    // With 32 keys the regular sample is intentionally skewed. Many
    // records land in one large range. Stability matters across chunks.
    let mut pairs: Vec<(usize, usize)> = (0..ITEMS + 3).map(|i| (i % 32, i)).collect();
    stable_sort_slice_by_key(par, &mut pairs, |a| a.0 as u64, |a| a.0);
    let mut index = 0;
    for key in 0..32 {
        let mut i = key;
        while i < ITEMS + 3 {
            assert_eq!(pairs[index], (key, i));
            i += 32;
            index += 1;
        }
    }
    assert_eq!(index, ITEMS + 3);
    let mut small = vec![5usize, 1, 6, 2, 5];
    sort_by_position(par, &mut small, |_| 0);
    assert_eq!(small, vec![1, 2, 5, 5, 6]);
    sort_slice_by_key(par, &mut small[..0], |i| *i as u64);
}

fn sections(par: &Par) {
    let calls = AtomicUsize::new(0);
    // These serial callbacks capture Cell. Only the parallel keep
    // function can be shared with the scheduler.
    let reads = Cell::new(0usize);
    let visits = Cell::new(0usize);
    let count = Cell::new(0usize);
    let kept = Kept {
        keep: &|_, _, roots| {
            calls.fetch_add(1, Relaxed);
            let mut mask = 0usize;
            for &root in roots {
                mask |= 1usize << root;
            }
            Ok(mask)
        },
        sections: &|_| {
            count.set(count.get() + 1);
            3
        },
        has: &|bits: &usize, s| *bits & (1 << s) != 0,
        uses: &|k, s, ask| {
            reads.set(reads.get() + 1);
            let next = k / 4 * 4 + (k + 1) % 4;
            ask(next, s);
            ask(next, s);
        },
        whole: &|k, bits, ask| {
            visits.set(visits.get() + 1);
            // Trigger two more passes through each four-object cycle.
            if k % 4 == 2 && *bits & 1 != 0 {
                ask(k - 2, 1);
            }
            if k % 4 == 2 && *bits & 2 != 0 {
                ask(k - 2, 2);
            }
        },
    };
    assert!(settle(par, Vec::new(), &kept).unwrap().is_empty());
    let roots = (0..OBJECTS).map(|k| if k % 4 == 0 { vec![0, 0] } else { vec![] }).collect();
    let states = settle(par, roots, &kept).unwrap();
    assert_eq!(states, vec![7usize; OBJECTS]);
    assert_eq!(count.get(), OBJECTS);
    assert_eq!(reads.get(), OBJECTS * 3);
    assert_eq!(visits.get(), OBJECTS / 4 * 15);
    assert_eq!(calls.load(Relaxed), visits.get());
    let fail =
        Kept { keep: &|_, k, _| Err(if k == 0 { String::from("first") } else { String::from("second") }), ..kept };
    assert_eq!(settle(par, vec![vec![], vec![]], &fail).unwrap_err(), "first");
    assert_eq!(visits.get(), OBJECTS / 4 * 15);
}

fn main() {
    for workers in [1, 2, 4] {
        let pool = ThreadPoolBuilder::new().num_threads(workers).build().unwrap();
        Par::install(&pool, |par| {
            assert_eq!(rayon::current_num_threads(), workers);
            sort(par, workers);
            sections(par);
        });
        println!(
            "workers={} words={} stable={} objects={} demands={} visits={}",
            workers,
            ITEMS,
            ITEMS + 3,
            OBJECTS,
            3 * OBJECTS,
            OBJECTS / 4 * 15
        );
    }
}
