// Exercise a pinned reader concurrently with real epoch reclamation.
use crossbeam_epoch::{Atomic, Collector, Owned};
use std::sync::Barrier;
use std::sync::atomic::{AtomicUsize, Ordering::*};

#[repr(align(32))]
struct Block(usize);
const COUNT: usize = 8192;
static DROPS: [AtomicUsize; COUNT + 1] = [const { AtomicUsize::new(0) }; COUNT + 1];

impl Drop for Block {
    fn drop(&mut self) {
        assert_eq!(DROPS[self.0].fetch_add(1, SeqCst), 0);
    }
}

fn main() {
    let collector = Collector::new();
    let pointer = Atomic::new(Block(0));
    let ready = Barrier::new(2);
    std::thread::scope(|scope| {
        scope.spawn(|| {
            let h = collector.register();
            let g = &h.pin();
            let saved = pointer.load_consume(g);
            ready.wait();
            ready.wait();
            // A retired object must remain live as long as this reader is pinned.
            assert_eq!(DROPS[0].load(SeqCst), 0);
            assert_eq!(unsafe { saved.deref() }.0, 0);
            let last = pointer.load(Acquire, g);
            assert_eq!(unsafe { last.deref() }.0, COUNT);
            assert_eq!(last.tag(), COUNT & 31);
        });
        ready.wait();
        let h = collector.register();
        for i in 1..=COUNT {
            let g = &h.pin();
            let old = pointer.swap(Owned::new(Block(i)).with_tag(i), AcqRel, g);
            assert_eq!(old.tag(), (i - 1) & 31);
            assert_eq!(unsafe { old.deref() }.0, i - 1);
            // Each node was removed once, and readers are pinned in the same collector.
            unsafe { g.defer_destroy(old) };
            if i.is_multiple_of(64) {
                g.flush();
            }
        }
        ready.wait();
    });
    // No other reader remains.
    unsafe { drop(pointer.into_owned()) };
    drop(collector);
    assert!(DROPS.iter().all(|n| n.load(SeqCst) == 1));
    println!("reclaimed {} nodes exactly once", COUNT + 1);
}
