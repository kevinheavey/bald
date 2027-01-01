// Exercise the retained writer and publication APIs without calling the
// hints that the selected application never uses.
use bald_par::Par;
use bald_parallel_write::{SeededOnce, SharedMut, UninitVec};
use std::mem::MaybeUninit;
use std::sync::atomic::{AtomicUsize, Ordering};

const GUARD: u64 = 0xf0e1_d2c3_b4a5_9687;
const LEAF: usize = 1024;

struct Batch<'a> {
    output: SharedMut<'a, MaybeUninit<u64>>,
    slot: SeededOnce<&'a [u64; 2], [u64; 4]>,
    builds: AtomicUsize,
    counts: &'a [AtomicUsize],
}

fn write(par: &Par, batch: &Batch<'_>, start: usize, end: usize) {
    if end - start > LEAF {
        let mid = start + (end - start) / 2;
        par.join(|p| write(p, batch, start, mid), |p| write(p, batch, mid, end));
        return;
    }
    let keys = batch.slot.get_or_init(|seed| {
        assert_eq!(batch.builds.fetch_add(1, Ordering::Relaxed), 0);
        [seed[0], seed[1], !seed[0], !seed[1]]
    });
    if !batch.counts.is_empty() {
        let worker = rayon::current_thread_index().unwrap();
        batch.counts[worker].fetch_add(end - start, Ordering::Relaxed);
    }
    // SAFETY: the root owns the interior of the vector. Every join
    // splits its interval at mid. Only leaves borrow, never a parent.
    let slots = unsafe { batch.output.range(start..end) };
    for (offset, slot) in slots.iter_mut().enumerate() {
        let index = start + offset;
        slot.write(keys[index % 4] ^ index as u64);
    }
}

fn run(par: &Par, n: usize, round: u64, counts: &[AtomicUsize]) {
    let seed = [round, round ^ 0xaa55_aa55_aa55_aa55];
    let mut data = UninitVec::with_spare::<7>(n + 2);
    data.prefault(par);
    let slots = data.slots_mut();
    slots[0].write(GUARD);
    slots[n + 1].write(!GUARD);
    let batch = Batch {
        output: SharedMut::new(&mut slots[1..n + 1]),
        slot: SeededOnce::new(&seed),
        builds: AtomicUsize::new(0),
        counts,
    };
    assert!(batch.slot.get().is_none());
    write(par, &batch, 0, n);
    assert_eq!(batch.slot.get().unwrap(), [seed[0], seed[1], !seed[0], !seed[1]]);
    assert_eq!(batch.builds.load(Ordering::Relaxed), 1);
    if !counts.is_empty() {
        let mut written = 0;
        for count in counts {
            written += count.swap(0, Ordering::Relaxed);
        }
        assert_eq!(written, n);
    }
    // SAFETY: both guards were initialized above. All leaves have joined
    // and wrote every element of the interior, including the last partial leaf.
    let result = unsafe { data.assume_init() };
    assert_eq!(result.len(), n + 2);
    assert!(result.capacity() >= n + 9);
    assert_eq!(result[0], GUARD);
    assert_eq!(result[n + 1], !GUARD);
    for (i, &value) in result[1..n + 1].iter().enumerate() {
        let expected = if i & 2 == 0 { seed[i & 1] } else { !seed[i & 1] };
        assert_eq!(value, expected ^ i as u64);
    }
}

fn main() {
    let workers = std::env::args().nth(1).unwrap().parse::<usize>().unwrap();
    let mode = std::env::args().nth(2).unwrap();
    let rounds = std::env::args().nth(3).unwrap().parse::<usize>().unwrap();
    assert!(matches!(workers, 1 | 2 | 4) && rounds > 0);
    assert!(mode == "plain" || mode == "counted");
    let pool = rayon::ThreadPoolBuilder::new().num_threads(workers).build().unwrap();
    let mut ids = Par::broadcast(&pool, |_, ctx| ctx.index());
    ids.sort_unstable();
    assert_eq!(ids.len(), workers);
    for (i, id) in ids.into_iter().enumerate() {
        assert_eq!(i, id);
    }
    let mut counts = Vec::new();
    if mode == "counted" {
        for _ in 0..workers {
            counts.push(AtomicUsize::new(0));
        }
    }
    Par::install(&pool, |par| {
        for n in [0, 1, LEAF - 1, LEAF, LEAF + 1, 2 * LEAF + 1, 16383, 16384, 16385] {
            run(par, n, n as u64, &counts);
        }
        for round in 0..rounds {
            run(par, 1_048_613, round as u64, &counts);
        }
    });
    println!("nested writes checked");
}
