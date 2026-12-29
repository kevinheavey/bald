//! Several threads in a scope.
use std::sync::atomic::{AtomicU64, AtomicUsize, Ordering};
use std::sync::{Mutex, OnceLock};
use std::thread;

#[derive(Debug, Clone, PartialEq)]
struct Part {
    name: String,
    items: Vec<u32>,
}

struct Totals {
    sums: Vec<AtomicU64>,
    calls: AtomicUsize,
}

impl Totals {
    fn new(n: usize) -> Self {
        Totals { sums: (0..n).map(|_| AtomicU64::new(0)).collect(), calls: AtomicUsize::new(0) }
    }

    fn add(&self, at: usize, x: u64) {
        self.sums[at].fetch_add(x, Ordering::Relaxed);
        self.calls.fetch_add(1, Ordering::Relaxed);
    }

    fn all(&self) -> Vec<u64> {
        self.sums.iter().map(|s| s.load(Ordering::Relaxed)).collect()
    }
}

fn sum(items: &[u32]) -> u64 {
    items.iter().map(|&x| u64::from(x)).sum()
}

fn beside(items: &[u32], name: &str) -> (Part, u64) {
    let mut seen = 0;
    let part = thread::scope(|scope| {
        let thread = scope.spawn(|| Part { name: format!("{name}{}", items.len()), items: items.to_vec() });
        for &item in items {
            seen += u64::from(item);
        }
        thread.join().unwrap()
    });
    (part, seen)
}

#[test]
fn work_beside_a_thread() {
    let (part, seen) = beside(&[3, 4], "ab");
    assert_eq!(part, Part { name: "ab2".into(), items: vec![3, 4] });
    assert_eq!(seen, 7);
}

#[test]
fn joined_in_another_order() {
    let items = vec![1u32, 2, 3];
    let whole = Part { name: "p".into(), items: vec![5] };
    let (a, b) = thread::scope(|scope| {
        let first = scope.spawn(|| sum(&items));
        let second = scope.spawn(|| whole.clone());
        let b = second.join().expect("second");
        let a = first.join().unwrap_or_else(|panic| std::panic::resume_unwind(panic));
        (a, b)
    });
    assert_eq!((a, &b), (6, &whole));
}

#[test]
fn a_list_of_threads() {
    let items: Vec<u32> = (0..100).collect();
    let mut got = Vec::new();
    thread::scope(|scope| {
        let threads: Vec<_> = (0..4)
            .map(|worker| {
                let items = &items;
                scope.spawn(move || items.iter().skip(worker).step_by(4).copied().collect::<Vec<_>>())
            })
            .collect();
        for (at, thread) in threads.into_iter().enumerate() {
            for item in thread.join().unwrap() {
                got.push((at, item));
            }
        }
    });
    assert_eq!(got.len(), 100);
    assert_eq!((got[0], got[25], got[99]), ((0, 0), (1, 1), (3, 99)));
}

#[test]
fn chained_joins() {
    let words = ["a", "bb", "ccc"];
    let sizes: Vec<usize> = thread::scope(|scope| {
        let threads: Vec<_> = words.iter().map(|word| scope.spawn(move || word.len())).collect();
        threads.into_iter().map(|thread| thread.join().unwrap()).collect()
    });
    assert_eq!(sizes, [1, 2, 3]);
    let texts: Vec<String> = thread::scope(|scope| {
        let threads: Vec<_> =
            (0..3usize).map(|n| scope.spawn(move || vec![words[n].to_owned(); n])).collect::<Vec<_>>();
        threads.into_iter().flat_map(|thread| thread.join().unwrap()).collect()
    });
    assert_eq!(texts, ["bb", "ccc", "ccc"]);
}

#[test]
fn only_started() {
    let totals = Totals::new(3);
    let items = [7u32, 8, 9];
    thread::scope(|scope| {
        for worker in 0..8u64 {
            let totals = &totals;
            scope.spawn(move || {
                for at in 0..3 {
                    totals.add(at, worker);
                }
            });
        }
        scope.spawn(|| totals.add(1, sum(&items)));
    });
    assert_eq!(totals.all(), [28, 52, 28]);
    assert_eq!(totals.calls.load(Ordering::Relaxed), 25);
}

#[test]
fn alone_it_may_change_anything() {
    let last = AtomicU64::new(u64::MAX);
    let list = Mutex::new(vec![1]);
    for n in [4, 9] {
        thread::scope(|scope| {
            scope.spawn(|| {
                let mut list = list.lock().unwrap();
                list.push(n);
                last.store(n + list.len() as u64, Ordering::Relaxed);
            });
        });
    }
    assert_eq!(last.load(Ordering::Relaxed), 12);
    assert_eq!(list.into_inner().unwrap(), [1, 4, 9]);
}

#[test]
fn a_scope_in_a_thread() {
    let items = [1u32, 2, 3, 4];
    let total: u64 = thread::scope(|scope| {
        let outer = scope.spawn(|| {
            let (a, b) = items.split_at(2);
            thread::scope(|scope| {
                let left = scope.spawn(|| sum(a));
                sum(b) * left.join().unwrap()
            })
        });
        outer.join().unwrap()
    });
    assert_eq!(total, 21);
}

#[test]
fn cells_filled_once() {
    let names = ["a", "b"];
    let sizes = thread::scope(|scope| {
        let thread = scope.spawn(|| {
            let cell: OnceLock<Vec<String>> = OnceLock::new();
            let first = cell.get_or_init(|| names.iter().map(|n| format!("{n}{n}{n}")).collect());
            first.iter().map(|n| n.len()).sum::<usize>() + cell.get().map_or(0, |v| v.len())
        });
        thread.join().unwrap()
    });
    assert_eq!(sizes, 8);
    let text: OnceLock<String> = OnceLock::new();
    let list = Mutex::new(vec![1u8]);
    for n in 2..5 {
        let mut list = list.lock().unwrap();
        let given = text.get_or_init(|| format!("{n}{}", list.len()));
        list.extend_from_slice(given.as_bytes());
    }
    assert_eq!(text.get().unwrap(), "21");
    assert_eq!(list.into_inner().unwrap(), b"\x01212121");
}

#[test]
fn nothing_to_start() {
    let n = 0;
    let out: Vec<u8> = thread::scope(|scope| {
        let threads: Vec<_> = (0..n).map(|x: u8| scope.spawn(move || x)).collect();
        threads.into_iter().map(|t| t.join().unwrap()).collect()
    });
    assert!(out.is_empty());
}

#[test]
#[should_panic]
fn a_thread_that_fails() {
    let items = [1u32];
    thread::scope(|scope| {
        scope.spawn(|| assert_eq!(items[0], 2));
    });
}

#[test]
#[should_panic]
fn a_joined_thread_that_fails() {
    let at = std::hint::black_box(3);
    let items = vec![1u32];
    thread::scope(|scope| {
        let thread = scope.spawn(|| items[at]);
        assert_eq!(thread.join().unwrap(), 1);
    });
}

#[test]
fn asleep() {
    let start = std::time::Instant::now();
    thread::sleep(std::time::Duration::from_millis(20));
    assert!(start.elapsed().as_nanos() >= 20_000_000);
}

fn order_in_a_list() -> usize {
    let list = Mutex::new(Vec::new());
    thread::scope(|scope| {
        for n in 0..3 {
            let list = &list;
            scope.spawn(move || list.lock().unwrap().push(n));
        }
    });
    list.into_inner().unwrap().len()
}

fn looks_at_the_sum() -> u64 {
    let sum = AtomicU64::new(0);
    thread::scope(|scope| {
        scope.spawn(|| {
            sum.fetch_add(1, Ordering::Relaxed);
        });
        sum.load(Ordering::Relaxed)
    })
}

fn two_kinds() -> u64 {
    let sum = AtomicU64::new(0);
    thread::scope(|scope| {
        scope.spawn(|| {
            sum.fetch_add(1, Ordering::Relaxed);
        });
        scope.spawn(|| {
            sum.fetch_max(7, Ordering::Relaxed);
        });
    });
    sum.into_inner()
}

fn uses_the_old_value() -> u64 {
    let sum = AtomicU64::new(0);
    thread::scope(|scope| {
        let a = scope.spawn(|| sum.fetch_add(1, Ordering::Relaxed));
        let b = scope.spawn(|| sum.fetch_add(1, Ordering::Relaxed));
        a.join().unwrap() + 2 * b.join().unwrap()
    })
}

fn prints() {
    thread::scope(|scope| {
        scope.spawn(|| eprintln!("a"));
        scope.spawn(|| eprintln!("b"));
    });
}

fn takes_a_value() -> usize {
    let items = vec![1u8, 2];
    thread::scope(|scope| {
        let thread = scope.spawn(move || items.len());
        thread.join().unwrap()
    })
}

fn changes_a_variable() -> u32 {
    let mut n = 1;
    thread::scope(|scope| {
        scope.spawn(|| n += 1);
    });
    n
}

fn joined_sometimes(join: bool) -> u32 {
    thread::scope(|scope| {
        let thread = scope.spawn(|| 3);
        if join { thread.join().unwrap() } else { 0 }
    })
}

fn failure_looked_at() -> bool {
    thread::scope(|scope| {
        let thread = scope.spawn(|| 3);
        thread.join().is_ok()
    })
}

fn starts<'a>(scope: &'a thread::Scope<'a, '_>) {
    scope.spawn(|| ());
}

fn scope_given_away() {
    thread::scope(|scope| starts(scope));
}

#[test]
fn refused() {
    assert_eq!((order_in_a_list(), two_kinds() > 6, uses_the_old_value() > 0), (3, true, true));
    assert_eq!((takes_a_value(), changes_a_variable(), joined_sometimes(true)), (2, 2, 3));
    assert!(looks_at_the_sum() < 2 && failure_looked_at());
    prints();
    scope_given_away();
}
