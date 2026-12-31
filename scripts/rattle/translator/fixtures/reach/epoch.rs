// Closed native client. Exercise the same tagged-pointer operations on both
// sides of the layout transformation and retain symbols for codegen checks.
use crossbeam_epoch::{Atomic, Owned, Shared};
use crossbeam_utils::atomic::AtomicCell;
use std::sync::atomic::{AtomicUsize, Ordering::*};

#[repr(align(64))]
pub struct Node(usize);
static DROPS: AtomicUsize = AtomicUsize::new(0);
impl Drop for Node {
    fn drop(&mut self) {
        DROPS.fetch_add(1, SeqCst);
    }
}
#[unsafe(no_mangle)]
#[inline(never)]
pub fn node_tag(p: Shared<'_, Node>) -> usize {
    p.tag()
}
#[unsafe(no_mangle)]
#[inline(never)]
pub fn set_tag(p: Shared<'_, Node>, tag: usize) -> Shared<'_, Node> {
    p.with_tag(tag)
}
#[unsafe(no_mangle)]
#[inline(never)]
pub fn byte_tag(p: Shared<'_, u8>) -> usize {
    p.tag()
}

unsafe fn length(s: &[u8]) -> usize {
    s.len()
}

fn main() {
    let slot: AtomicCell<unsafe fn(&[u8]) -> usize> = AtomicCell::new(length);
    let length = slot.load();
    assert_eq!(unsafe { length(b"abc") }, 3);
    let guard = &crossbeam_epoch::pin();
    let bytes = Atomic::new(10u8);
    assert_eq!(byte_tag(bytes.load(Acquire, guard).with_tag(usize::MAX)), 0);
    // Single owner and no outstanding use of the byte pointer.
    unsafe { drop(bytes.into_owned()) };
    let value = Atomic::from(Owned::new(Node(10)).with_tag(64 + 42));
    let original = value.load(Acquire, guard);
    assert_eq!(node_tag(original), 42);
    let changed = set_tag(original, usize::MAX);
    assert_eq!(node_tag(changed), 63);
    assert_eq!(original.as_raw(), changed.as_raw());
    let err = value.compare_exchange(changed, Owned::new(Node(1)), AcqRel, Acquire, guard).unwrap_err();
    assert_eq!(err.current, original);
    assert_eq!(err.new.0, 1);
    drop(err.new);
    let next = value
        .compare_exchange(original, Owned::new(Node(99)).with_tag(17), AcqRel, Acquire, guard)
        .unwrap_or_else(|_| panic!("CAS failed"));
    assert_eq!(node_tag(next), 17);
    assert_eq!(unsafe { next.deref().0 }, 99);
    assert_eq!(DROPS.load(SeqCst), 1);
    // No other threads have access to either node; the old reference is
    // unused after the successful exchange, and the atomic is consumed.
    unsafe {
        drop(original.into_owned());
        drop(value.into_owned());
    }
    assert_eq!(DROPS.load(SeqCst), 3);
    println!("tags 0 42 63 17, dropped 3");
}
