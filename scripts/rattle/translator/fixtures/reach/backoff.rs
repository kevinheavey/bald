use core::sync::atomic::{AtomicUsize, Ordering};
use crossbeam_utils::atomic::AtomicConsume;
use crossbeam_utils::{Backoff, CachePadded};
const _: () = assert!(core::mem::align_of::<CachePadded<u8>>() == 128);
const _: () = assert!(core::mem::size_of::<CachePadded<u8>>() == 128);
fn main() {
    let a = CachePadded::new(AtomicUsize::new(8));
    let cells = [CachePadded::new(0u8), CachePadded::new(0u8)];
    assert_eq!((&*cells[1] as *const u8).addr() - (&*cells[0] as *const u8).addr(), 128);
    assert_eq!((&*cells[0] as *const u8).addr() % 128, 0);
    assert_eq!(a.load_consume(), 8);
    a.store(9, Ordering::Release);
    assert_eq!(a.load_consume(), 9);
    let b = Backoff::new();
    for _ in 0..7 {
        b.spin();
    }
    for _ in 0..4 {
        assert!(!b.is_completed());
        b.snooze();
    }
    assert!(b.is_completed());
    b.reset();
    assert!(!b.is_completed());
    println!("cache padding 128, acquire load 9, completed and reset");
}
