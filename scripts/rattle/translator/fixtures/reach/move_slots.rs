use move_slots::flatten;
use std::sync::atomic::{AtomicUsize, Ordering};

struct Owner<'a>(&'a AtomicUsize, Box<usize>);

impl Drop for Owner<'_> {
    fn drop(&mut self) {
        self.0.fetch_add(1, Ordering::Relaxed);
    }
}

fn check(a: usize, b: usize, reserve: usize) {
    let drops = AtomicUsize::new(0);
    let mut first = Vec::with_capacity(a + 1);
    let mut second = Vec::with_capacity(b + 9);
    for i in 0..a {
        first.push(Owner(&drops, Box::new(i)));
    }
    for i in 0..b {
        second.push(Owner(&drops, Box::new(a + i)));
    }
    let mut out = flatten(first, second, reserve);
    assert_eq!(drops.load(Ordering::Relaxed), 0);
    assert_eq!(out.len(), a + b);
    assert!(out.capacity() >= reserve);
    let base = out.as_ptr();
    for i in a + b..reserve {
        out.push(Owner(&drops, Box::new(i)));
    }
    assert_eq!(out.as_ptr(), base);
    for (i, item) in out.iter().enumerate() {
        assert_eq!(i, *item.1);
    }
    let len = out.len();
    drop(out);
    assert_eq!(drops.load(Ordering::Relaxed), len);
}

fn main() {
    for a in [0, 1, 15, 4097] {
        for b in [0, 1, 8, 127] {
            check(a, b, 0);
            check(a, b, a + b + 5);
        }
    }
    println!("range pairs 32");
}
