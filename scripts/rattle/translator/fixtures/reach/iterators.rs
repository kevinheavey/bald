use bald_par::{Once, Par, ParIteratorExt};
use rayon::ThreadPoolBuilder;
use rayon::prelude::*;
use std::borrow::Cow;
use std::collections::BTreeSet;
use std::ffi::{OsStr, OsString};
use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};

static DROPS: AtomicUsize = AtomicUsize::new(0);
const N: usize = 65536;

struct Record(usize);
impl Drop for Record {
    fn drop(&mut self) {
        DROPS.fetch_add(1, Relaxed);
    }
}

fn scramble(i: usize) -> usize {
    (40503 * i + 7) & (N - 1)
}

fn sort(par: &Par) {
    let mut items: Vec<usize> = par.into_iter(0..N).map_par(|_, i| scramble(i)).collect();
    for i in 0..N {
        assert_eq!(items[i], scramble(i));
    }
    par.sort_unstable(&mut items);
    for i in 0..N {
        assert_eq!(items[i], i);
    }
    let mut pairs: Vec<(usize, usize)> = par.into_iter(0..N).map(|i| (scramble(i) % 64, i)).collect();
    let mut cached = pairs.clone();
    par.sort_by_key(&mut pairs, |t| t.0);
    par.sort_by_cached_key(&mut cached, |t| t.0);
    for i in 0..N {
        assert_eq!(pairs[i], cached[i]);
        assert_eq!(pairs[i].0, i / (N / 64));
        assert_eq!(pairs[i].0, scramble(pairs[i].1) % 64);
        if i % (N / 64) != 0 {
            assert!(pairs[i - 1].1 < pairs[i].1);
        }
    }
    par.sort_unstable_by_key(&mut cached, |t| t.1);
    for i in 0..N {
        assert_eq!(cached[i].1, i);
    }
}

fn slices(par: &Par) {
    let mut a: Vec<usize> = par.into_iter(0..N).collect();
    par.chunks_mut(&mut a, 127).enumerate().for_each_par(|_, (n, chunk)| {
        for x in chunk {
            *x += n;
        }
    });
    let count = par.chunks(&a, 127).map(|s| s.len()).sum::<usize>();
    assert_eq!(count, N);
    let borders = par.windows(&a, 2).filter(|w| w[1] == w[0] + 2).count();
    assert_eq!(borders, (N - 1) / 127);
    let fixed = a.par_array_windows::<2>().filter(|w| w[1] == w[0] + 2).count();
    assert_eq!(fixed, borders);
    assert_eq!(a.par_array_windows::<1>().count(), N);
    assert_eq!(a[..7].par_array_windows::<8>().count(), 0);
    for i in 0..N {
        assert_eq!(a[i], i + i / 127);
    }
    let mut keys = vec![777; N * 2];
    let mut values = vec![888; N * 2];
    let ka = keys.as_ptr();
    let va = values.as_ptr();
    par.into_iter(0..N).map(|n| (n, scramble(n))).unzip_into_vecs(&mut keys, &mut values);
    assert!(keys.as_ptr() == ka && values.as_ptr() == va);
    assert_eq!(keys.len(), N);
    assert_eq!(values.len(), N);
    for i in 0..N {
        assert_eq!(keys[i], i);
        assert_eq!(values[i], scramble(i));
    }
    let mut runs: Vec<usize> = par.into_iter(0..N).map(|x| x / 37).collect();
    let shared: Vec<usize> = runs.par_chunk_by(|a, b| a == b).map(|s| s.len()).collect();
    let sizes: Vec<usize> = par.chunk_by_mut(&mut runs, |a, b| a == b).map(|s| s.len()).collect();
    assert_eq!(shared, sizes);
    assert_eq!(sizes.len(), N / 37 + 1);
    assert_eq!(sizes[N / 37], N % 37);
    assert!(sizes[..N / 37].iter().all(|x| *x == 37));
}

fn extend(par: &Par) {
    let input: Vec<usize> = par.into_iter(0..4096).map(|i| i % 101).collect();
    let mut set = BTreeSet::new();
    set.insert(123usize);
    set.par_extend(input.par_iter());
    set.par_extend(input.par_iter().filter(|i| **i < 75));
    assert_eq!(set.len(), 102);
    assert!(set.contains(&123));
    for i in 0..101 {
        assert!(set.contains(&i));
    }
    let mut os = OsString::from("x");
    os.par_extend(par.into_iter(0..80).map(|_| OsStr::new("ab")));
    os.par_extend(par.into_iter(0..50).filter(|x| x % 2 == 0).map(|_| OsString::from("ø")));
    let more: Vec<Cow<'static, OsStr>> = vec![Cow::Borrowed(OsStr::new("!")), Cow::Owned(OsString::from("Z"))];
    os.par_extend(more);
    let mut expected = String::from("x");
    for _ in 0..80 {
        expected.push_str("ab");
    }
    for _ in 0..25 {
        expected.push_str("ø");
    }
    expected.push_str("!Z");
    assert_eq!(os, OsString::from(expected));
    let mut text = String::from(">");
    text.par_extend(par.into_iter(0..50).map(|_| String::from("ab").into_boxed_str()));
    text.par_extend(par.into_iter(0..50).filter(|x| x % 2 == 1).map(|_| String::from("ø").into_boxed_str()));
    assert_eq!(text, format!(">{}{}", "ab".repeat(50), "ø".repeat(25)));
    let cow: Cow<'static, str> = par.into_iter(0..100).map(|_| 'a').collect();
    assert!(matches!(cow, Cow::Owned(_)));
    assert_eq!(cow.into_owned(), "a".repeat(100));
}

fn ownership(par: &Par) {
    let records: Vec<Record> = par.into_iter(0..N).map(Record).collect();
    assert_eq!(DROPS.load(Relaxed), 0);
    let found = par.into_iter(records).find_first(|v| v.0 % 127 == 126).unwrap();
    assert_eq!(found.0, 126);
    assert_eq!(DROPS.load(Relaxed), N - 1);
    drop(found);
    assert_eq!(DROPS.swap(0, Relaxed), N);
    let a = Once::new();
    let b = Once::new();
    assert!(a == b);
    par.into_iter(0..128).for_each(|_| assert_eq!(*a.get_or_init(|| 42), 42));
    assert!(a != b);
    b.set(42).unwrap();
    assert!(a == b);
}

fn main() {
    for workers in [1, 2, 4] {
        let pool = ThreadPoolBuilder::new().num_threads(workers).build().unwrap();
        Par::install(&pool, |p| {
            assert_eq!(rayon::current_num_threads(), workers);
            sort(p);
            slices(p);
            extend(p);
            ownership(p);
        });
        println!("workers={} elements={} ordered stable chunks windows unzip extend drops once", workers, N);
    }
}
