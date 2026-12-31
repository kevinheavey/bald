// Concurrent dispatch and publication. Pass one argument for the separate panic check. No CPU feature assumptions in the workers.
use crossbeam_utils::atomic::AtomicCell;
use std::sync::Barrier;
use std::sync::atomic::{AtomicUsize, Ordering};

type Entry = unsafe fn(&[u8]) -> usize;
static ENTRY: AtomicCell<Entry> = AtomicCell::new(first);
const _: () = assert!(AtomicCell::<Entry>::is_lock_free());
const _: () = assert!(!AtomicCell::<[u8; 8]>::is_lock_free());
const _: () = assert!(align_of::<AtomicCell<Entry>>() == align_of::<Entry>());

unsafe fn first(s: &[u8]) -> usize {
    s.len()
}
unsafe fn second(s: &[u8]) -> usize {
    s.len() + 1
}

// Keep stable symbols for comparing optimized x86-64 code.
#[inline(never)]
pub fn read_entry() -> Entry {
    ENTRY.load()
}
#[inline(never)]
pub fn write_entry(p: Entry) {
    ENTRY.store(p)
}
#[inline(never)]
pub fn swap_entry(p: Entry) -> Entry {
    ENTRY.swap(p)
}

struct Guard<'a>(&'a AtomicUsize);
impl Drop for Guard<'_> {
    fn drop(&mut self) {
        self.0.fetch_add(1, Ordering::SeqCst);
    }
}

fn main() {
    let start = Barrier::new(4);
    let drops = AtomicUsize::new(0);
    let slot = AtomicCell::new(Guard(&drops));
    std::thread::scope(|s| {
        for worker in 0..4 {
            let (start, drops, slot) = (&start, &drops, &slot);
            s.spawn(move || {
                start.wait();
                for i in 0..10000 {
                    let entry = if (i + worker) % 2 == 0 {
                        write_entry(first);
                        slot.store(Guard(drops));
                        read_entry()
                    } else {
                        drop(slot.swap(Guard(drops)));
                        swap_entry(std::hint::black_box(second as Entry))
                    };
                    // SAFETY: both entries accept any slice and stay live throughout the test.
                    assert!(matches!(unsafe { entry(&[1, 2, 3]) }, 3 | 4));
                }
            });
        }
    });
    assert_eq!(drops.load(Ordering::SeqCst), 40000);
    drop(slot);
    assert_eq!(drops.load(Ordering::SeqCst), 40001);
    // A separate process checks unwind in Rust and the abort boundary
    // in Rattle. Run all normal publication checks in both modes first.
    // Publication uses the original release store and acquire load.
    let payload = AtomicUsize::new(0);
    write_entry(first);
    std::thread::scope(|s| {
        s.spawn(|| {
            payload.store(42, Ordering::Relaxed);
            write_entry(second);
        });
        // SAFETY: the stored functions are the two statically defined entries.
        while unsafe { read_entry()(&[]) } == 0 {
            std::hint::spin_loop();
        }
        assert_eq!(payload.load(Ordering::Relaxed), 42);
    });
    if std::env::args().count() > 1 {
        let result = std::panic::catch_unwind(|| {
            let owned = AtomicCell::new(Guard(&drops));
            owned.store(Guard(&drops));
            panic!("unwind the owning slot");
        });
        assert!(result.is_err());
        assert_eq!(drops.load(Ordering::SeqCst), 40003);
    }
    println!("published 42, dropped {}", drops.load(Ordering::SeqCst));
}
