// Shared driver for the original and translated write primitives. No
// timing-dependent output. The harness runs failing cases separately.
use bald_par::Par;
use bald_parallel_write::{
    SeededOnce, SharedInit, SharedMut, UninitVec, append_runs, assume_init_mut, assume_init_prefix,
    assume_init_prefix_mut, in_ordinal_order, par_flatten, par_flatten_with_capacity, prefault_uninit, prefetch_ahead,
    prefetch_read, prefetch_read_at, runs, set_prefetch_ahead,
};
use rayon::prelude::*;
use std::mem::MaybeUninit;
use std::sync::atomic::{AtomicUsize, Ordering};

struct Token<'a> {
    id: usize,
    drops: &'a AtomicUsize,
}

impl Drop for Token<'_> {
    fn drop(&mut self) {
        self.drops.fetch_add(1, Ordering::Relaxed);
    }
}

fn verify(items: Vec<Token<'_>>, drops: &[AtomicUsize]) {
    assert_eq!(items.len(), drops.len());
    for (i, item) in items.iter().enumerate() {
        assert_eq!(item.id, i);
        assert_eq!(drops[i].load(Ordering::Relaxed), 0);
    }
    drop(items);
    for count in drops {
        assert_eq!(count.load(Ordering::Relaxed), 1);
    }
}

fn counters(n: usize) -> Vec<AtomicUsize> {
    (0..n).map(|_| AtomicUsize::new(0)).collect()
}

// Exercise both the no-touch threshold and the actual address of
// every prefault. Fill byte storage with a sentinel beforehand so the
// check need not read any uninitialized bytes, even outside the view.
fn page_starts(pool: &rayon::ThreadPool) {
    const RUN: usize = 256 * 1024;
    const PAGE: usize = 4096;
    let mut bytes = vec![MaybeUninit::new(0xa5u8); 6 * RUN];
    let base = bytes.as_ptr() as usize;
    let boundary = 2 * RUN - base % RUN;
    for (start, n) in [
        (boundary, 2 * PAGE - 1),
        (boundary, 2 * PAGE),
        (boundary + 1, 2 * PAGE),
        (boundary - PAGE, 2 * RUN + PAGE),
        (boundary - 3, 3 * RUN + 5),
    ] {
        bytes.fill(MaybeUninit::new(0xa5));
        Par::install(pool, |par| prefault_uninit(par, &mut bytes[start..start + n]));
        assert_eq!(bytes.as_ptr() as usize, base);
        // SAFETY: all bytes started initialized. Every store wrote a
        // valid byte and every worker has returned.
        let view = unsafe { assume_init_prefix(&bytes, bytes.len()) };
        for (i, &observed) in view.iter().enumerate() {
            let touched = n >= 2 * PAGE && i >= start && i < start + n && (base + i) % PAGE == 0;
            assert_eq!(observed, if touched { 0 } else { 0xa5 });
        }
    }
    // The public hint can address an empty suffix. It must not require
    // a load of the byte just beyond the buffer.
    assert!(!prefetch_ahead());
    set_prefetch_ahead(true);
    assert!(prefetch_ahead());
    prefetch_read(&bytes[..]);
    prefetch_read_at(&bytes, bytes.len());
    prefetch_read_at(&bytes[bytes.len()..], 0);
    set_prefetch_ahead(false);
    assert!(!prefetch_ahead());
}

static ZERO_DROPS: AtomicUsize = AtomicUsize::new(0);
struct Empty;
impl Drop for Empty {
    fn drop(&mut self) {
        ZERO_DROPS.fetch_add(1, Ordering::Relaxed);
    }
}

fn moves(par: &Par) {
    let mut empty = par_flatten_with_capacity::<u64>(par, vec![vec![], vec![]], 7);
    assert!(empty.is_empty());
    assert!(empty.capacity() >= 7);
    empty.push(1);
    assert!(par_flatten::<String>(par, Vec::new()).is_empty());
    let zst = par_flatten(par, vec![vec![Empty, Empty], Vec::new(), vec![Empty]]);
    assert_eq!(zst.len(), 3);
    assert_eq!(ZERO_DROPS.load(Ordering::Relaxed), 0);
    drop(zst);
    assert_eq!(ZERO_DROPS.load(Ordering::Relaxed), 3);
    let mut n = 0;
    for part in 0..257 {
        n += part % 79;
    }
    let drops = counters(n);
    let mut parts = Vec::new();
    let mut id = 0;
    for part in 0..257 {
        let mut row = Vec::new();
        for _ in 0..part % 79 {
            row.push(Token { id, drops: &drops[id] });
            id += 1;
        }
        parts.push(row);
    }
    let out = par_flatten_with_capacity(par, parts, n + 17);
    assert!(out.capacity() >= n + 17);
    verify(out, &drops);
    let strings = par_flatten(par, vec![vec![String::from("first")], vec![], vec![String::from("last")]]);
    assert_eq!(strings[0], "first");
    assert_eq!(strings[1], "last");

    // Reverse the input, then distribute it over shards. Adjacent
    // ordinals around a word or a 4096-word boundary go to different jobs.
    let block = 4096 * 64;
    let ordinals = [0, 1, 62, 63, 64, 65, block - 1, block, block + 1, 2 * block - 1, 2 * block + 3];
    let counts = counters(ordinals.len());
    let mut shards = vec![Vec::new(), Vec::new(), Vec::new(), Vec::new()];
    for i in (0..ordinals.len()).rev() {
        shards[i % 3].push((ordinals[i], Token { id: i, drops: &counts[i] }));
    }
    verify(in_ordinal_order(par, shards, 2 * block + 4), &counts);
    assert!(in_ordinal_order::<usize>(par, vec![vec![]], 0).is_empty());
    let mut dense = Vec::new();
    for shard in 0..64 {
        let mut part = Vec::new();
        for j in 0..256 {
            let at = (j * 64 + shard) ^ 16383;
            part.push((at, at + 1));
        }
        dense.push(part);
    }
    let values = in_ordinal_order(par, dense, 16384);
    assert_eq!(values.len(), 16384);
    for (i, value) in values.iter().enumerate() {
        assert_eq!(*value, i + 1);
    }
}

fn write_ranges(pool: &rayon::ThreadPool, workers: usize) {
    let width = 1031;
    let mut data = vec![usize::MAX; width * workers + 2];
    let n = data.len();
    let view = SharedMut::new(&mut data);
    assert_eq!(view.len(), n);
    assert!(!view.is_empty());
    let base = view.as_mut_ptr() as usize;
    let ids = Par::broadcast(pool, |_, context| {
        let id = context.index();
        let start = id * width + 1;
        let source = [start, start + 1];
        // SAFETY: distinct workers own consecutive non-overlapping
        // intervals. The stack pair is disjoint from the destination.
        unsafe {
            view.copy_from_nonoverlapping(start, source.as_ptr(), 2);
            view.write(start + 2, start + 2);
            let rest = view.range(start + 3..start + width);
            for (j, word) in rest.iter_mut().enumerate() {
                *word = start + 3 + j;
            }
        }
        id
    });
    assert_eq!(ids.len(), workers);
    for i in 0..workers {
        assert_eq!(ids[i], i);
    }
    // SAFETY: broadcast has joined every worker. The empty range has
    // ended before the exclusive whole-allocation borrow.
    assert!(unsafe { view.range(n..n) }.is_empty());
    let all = unsafe { view.as_mut_slice() };
    assert_eq!(all.as_ptr() as usize, base);
    assert_eq!(all[0], usize::MAX);
    assert_eq!(all[n - 1], usize::MAX);
    for (i, value) in all.iter().enumerate().take(n - 1).skip(1) {
        assert_eq!(*value, i);
    }
}

fn storage(pool: &rayon::ThreadPool, workers: usize) {
    let n = workers * 53;
    let drops = counters(n + 3);
    let mut buffer = UninitVec::with_spare::<3>(n);
    let ptr = buffer.slots_mut().as_ptr() as usize;
    let slots = buffer.writer();
    assert_eq!(slots.len(), n);
    assert!(!slots.is_empty());
    Par::broadcast(pool, |_, context| {
        for k in 0..53 {
            let id = k * workers + context.index();
            // SAFETY: (k,worker) enumerates 0..n bijectively.
            unsafe { slots.write(id, Token { id, drops: &drops[id] }) };
        }
    });
    // SAFETY: all writers joined. The spare tail was never exposed.
    let mut values = unsafe { buffer.assume_init() };
    assert_eq!(values.as_ptr() as usize, ptr);
    assert_eq!(values.len(), n);
    assert!(values.capacity() >= n + 3);
    for id in n..n + 3 {
        values.push(Token { id, drops: &drops[id] });
    }
    assert_eq!(values.as_ptr() as usize, ptr);
    verify(values, &drops);

    let mut tiny = [MaybeUninit::<usize>::uninit(); 9];
    let pointer = tiny.as_ptr() as usize;
    assert!(unsafe { assume_init_prefix(&tiny, 0) }.is_empty());
    let writer = SharedInit::new(&mut tiny[..5]);
    for i in 0..5 {
        unsafe { writer.write(i, 3 * i) };
    }
    // SAFETY: only the first five values have been written.
    let head = unsafe { assume_init_prefix_mut(&mut tiny, 5) };
    assert_eq!(head.as_ptr() as usize, pointer);
    head[4] += 1;
    assert_eq!(unsafe { assume_init_prefix(&tiny, 5) }, &[0, 3, 6, 9, 13]);
    for slot in &mut tiny[5..] {
        slot.write(8);
    }
    assert_eq!(unsafe { assume_init_mut(&mut tiny) }[8], 8);
    let mut zero = UninitVec::<()>::new(0);
    assert!(zero.writer().is_empty());
    assert!(unsafe { zero.assume_init() }.is_empty());
    let mut pages = UninitVec::<usize>::new(131075);
    Par::install(pool, |par| pages.prefault(par));
    let page_slots = pages.writer();
    Par::install(pool, |par| {
        par.into_iter(0..131075usize).for_each(|i| unsafe { page_slots.write(i, i + 5) });
    });
    let filled = unsafe { pages.assume_init() };
    for (i, value) in filled.iter().enumerate() {
        assert_eq!(*value, i + 5);
    }
}

fn publish(pool: &rayon::ThreadPool, workers: usize) {
    for round in 0..32usize {
        let built = AtomicUsize::new(0);
        let ready = AtomicUsize::new(0);
        let seed = [round, round + 17];
        let slot = SeededOnce::new(&seed);
        assert!(slot.get().is_none());
        let answers = Par::broadcast(pool, |_, context| {
            // Force all advertised workers to participate concurrently.
            ready.fetch_add(1, Ordering::AcqRel);
            while ready.load(Ordering::Acquire) != workers {
                std::hint::spin_loop();
            }
            let worker = context.index();
            let answer = slot.get_or_init(|s| {
                assert_eq!(s.as_ptr(), seed.as_ptr());
                assert_eq!(built.fetch_add(1, Ordering::Relaxed), 0);
                [s[1], s[0], worker, s[1] ^ s[0]]
            });
            assert_eq!(slot.get(), Some(answer));
            answer
        });
        let result = slot.get().unwrap();
        assert_eq!(result[0], round + 17);
        assert_eq!(result[1], round);
        assert!(result[2] < workers);
        assert_eq!(result[3], (round + 17) ^ round);
        assert_eq!(answers.len(), workers);
        for answer in answers {
            assert_eq!(answer, result);
        }
        assert_eq!(built.load(Ordering::Relaxed), 1);
    }
}

fn append(par: &Par, pool: &rayon::ThreadPool) {
    for n in [0, 7, 16383, 16384, 16385] {
        let left = vec![3usize; n / 2];
        let right = vec![4usize; n - left.len()];
        let mut out = vec![99usize];
        let slices = [left.as_slice(), &[], right.as_slice()];
        append_runs(par, Some(pool), &mut out, slices.into_iter());
        assert_eq!(out.len(), n + 1);
        assert_eq!(out[0], 99);
        assert_eq!(&out[1..1 + left.len()], left.as_slice());
        assert_eq!(&out[1 + left.len()..], right.as_slice());
    }
    let jobs = par.into_iter(0..512usize).map(|i| (i / 3)..((i + 1) / 3));
    let out = runs::collect(jobs, |i| i / 3);
    assert_eq!(out.len(), 512 / 3);
    for (i, word) in out.iter().enumerate() {
        assert_eq!(*word, i);
    }
}

fn main() {
    let workers = std::env::args().nth(1).unwrap().parse::<usize>().unwrap();
    let pool = rayon::ThreadPoolBuilder::new().num_threads(workers).build().unwrap();
    let mode = std::env::args().nth(2).unwrap();
    if mode == "duplicate" {
        Par::install(&pool, |par| in_ordinal_order(par, vec![vec![(3, 1)], vec![(3, 2)]], 4));
    } else if mode == "padding" {
        Par::install(&pool, |par| in_ordinal_order(par, vec![vec![(65, 7)]], 65));
    } else if mode == "overflow" {
        let _ = UninitVec::<()>::with_spare::<1>(usize::MAX);
    } else if mode == "length" {
        Par::install(&pool, |par| runs::collect(par.into_iter(vec![0..2usize]), |i| i));
    } else {
        assert_eq!(mode, "valid");
        page_starts(&pool);
        write_ranges(&pool, workers);
        storage(&pool, workers);
        publish(&pool, workers);
        Par::install(&pool, |par| {
            moves(par);
            append(par, &pool);
        });
    }
    println!("completed {} {}", workers, mode);
}
