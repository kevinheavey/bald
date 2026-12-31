use std::sync::atomic::{
    AtomicUsize,
    Ordering::{Acquire, Relaxed, Release},
};
use std::sync::{Arc, Weak};
use std::thread;

static DROPS: AtomicUsize = AtomicUsize::new(0);
static PRE: AtomicUsize = AtomicUsize::new(0);
static POST: AtomicUsize = AtomicUsize::new(0);
static START: AtomicUsize = AtomicUsize::new(0);
static END: AtomicUsize = AtomicUsize::new(0);

struct Item {
    value: usize,
    link: Weak<Item>,
}
impl Drop for Item {
    fn drop(&mut self) {
        assert!(self.link.upgrade().is_none());
        DROPS.fetch_add(1, Relaxed);
    }
}

fn sample(round: usize) {
    let old = DROPS.load(Relaxed);
    let mut handle = None;
    let main = Arc::new_cyclic(|this: &Weak<Item>| {
        assert!(this.upgrade().is_none());
        let captured = this.clone();
        handle = Some(thread::spawn(move || {
            assert!(captured.upgrade().is_none());
            PRE.store(round, Release);
            while START.load(Acquire) != round {
                core::hint::spin_loop();
            }
            let carry = captured.upgrade().unwrap();
            let duplicate = carry.clone();
            assert_eq!(carry.value, round);
            drop(carry);
            POST.store(round, Release);
            while END.load(Acquire) != round {
                core::hint::spin_loop();
            }
            let again = captured.upgrade().unwrap();
            assert_eq!(again.value, round);
            drop(duplicate);
            drop(again);
            assert!(captured.upgrade().is_none());
        }));
        while PRE.load(Acquire) != round {
            core::hint::spin_loop();
        }
        Item { value: round, link: this.clone() }
    });
    let late = Arc::downgrade(&main);
    let temp = main.link.upgrade().unwrap();
    let other = temp.clone();
    assert_eq!(other.value, round);
    drop(temp);
    drop(other);
    START.store(round, Release);
    while POST.load(Acquire) != round {
        core::hint::spin_loop();
    }
    drop(main);
    assert_eq!(DROPS.load(Relaxed), old);
    END.store(round, Release);
    assert!(handle.take().unwrap().join().is_ok());
    assert!(late.upgrade().is_none());
    assert_eq!(DROPS.load(Relaxed), old + 1);
}

fn race(round: usize) {
    let old = DROPS.load(Relaxed);
    let mut threads = Vec::new();
    let main = Arc::new_cyclic(|this: &Weak<Item>| Item { value: round, link: this.clone() });
    let late = Arc::downgrade(&main);
    for _ in 0..4 {
        let w = main.link.clone();
        threads.push(thread::spawn(move || {
            for _ in 0..256 {
                if let Some(x) = w.upgrade() {
                    let y = x.clone();
                    assert_eq!(y.value, round);
                } else {
                    assert!(w.upgrade().is_none());
                    break;
                }
            }
        }));
    }
    drop(main);
    for thread in threads {
        assert!(thread.join().is_ok());
    }
    assert_eq!(DROPS.load(Relaxed), old + 1);
    assert!(late.upgrade().is_none());
}

fn main() {
    for i in 1..=25 {
        sample(i);
        race(i);
    }
    println!("{} drops", DROPS.load(Relaxed));
}
