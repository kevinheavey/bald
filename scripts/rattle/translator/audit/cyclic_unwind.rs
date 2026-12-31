use core::alloc::Layout;
use std::alloc::{GlobalAlloc, System};
use std::sync::{Arc, Weak};

struct Meter;
static RESERVE: AtomicUsize = AtomicUsize::new(0);
static RELEASE: AtomicUsize = AtomicUsize::new(0);
static SIZE: AtomicUsize = AtomicUsize::new(0);
static ALIGN: AtomicUsize = AtomicUsize::new(0);

#[global_allocator]
static HEAP: Meter = Meter;

// The instrumentation records layouts without doing any allocation of its own.
unsafe impl GlobalAlloc for Meter {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        RESERVE.fetch_add(1, Relaxed);
        SIZE.store(layout.size(), Relaxed);
        ALIGN.store(layout.align(), Relaxed);
        unsafe { System.alloc(layout) }
    }
    unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
        RELEASE.fetch_add(1, Relaxed);
        unsafe { System.dealloc(ptr, layout) }
    }
}

#[repr(align(64))]
struct Padded(usize);

fn measure_layout() {
    let from = RESERVE.load(Relaxed);
    let until = RELEASE.load(Relaxed);
    let owner = Arc::new_cyclic(|weak: &Weak<Padded>| {
        assert!(weak.upgrade().is_none());
        Padded(core::hint::black_box(7))
    });
    let saved = Arc::downgrade(&owner);
    let copy = owner.clone();
    let borrowed = saved.upgrade().unwrap();
    assert_eq!(borrowed.0, 7);
    let size = SIZE.load(Relaxed);
    let align = ALIGN.load(Relaxed);
    drop(owner);
    drop(copy);
    drop(borrowed);
    assert!(saved.upgrade().is_none());
    assert_eq!(RELEASE.load(Relaxed), until);
    drop(saved);
    assert_eq!(RELEASE.load(Relaxed), until + 1);
    assert_eq!(RESERVE.load(Relaxed), from + 1);
    println!("storage {} {}", size, align);
}
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};
static DROPS: AtomicUsize = AtomicUsize::new(0);
struct User(u8);
impl Drop for User {
    fn drop(&mut self) {
        DROPS.fetch_add(1, Relaxed);
        if self.0 == 9 {
            panic!("payload");
        }
    }
}
fn main() {
    measure_layout();
    let _old = std::panic::take_hook();
    std::panic::set_hook(Box::new(|_| {}));
    let mut survivor = None;
    let fail = catch_unwind(AssertUnwindSafe(|| {
        let _ = Arc::new_cyclic(|me: &Weak<User>| {
            survivor = Some(me.clone());
            panic!("early");
        });
    }));
    assert!(fail.is_err());
    let weak = survivor.take().unwrap();
    assert!(weak.upgrade().is_none());
    assert_eq!(DROPS.load(Relaxed), 0);
    drop(weak);
    let root = Arc::new_cyclic(|me: &Weak<User>| {
        survivor = Some(me.clone());
        User(9)
    });
    let weak = survivor.take().unwrap();
    let fail = catch_unwind(AssertUnwindSafe(|| drop(root)));
    assert!(fail.is_err());
    assert!(weak.upgrade().is_none());
    assert_eq!(DROPS.load(Relaxed), 1);
    drop(weak);
    let root = Arc::new_cyclic(|_: &Weak<User>| User(9));
    let fail = catch_unwind(AssertUnwindSafe(|| drop(root)));
    assert!(fail.is_err());
    assert_eq!(DROPS.load(Relaxed), 2);
    println!("constructor and destructor unwind ok");
}
