use bald_arena_core::StorageOwner;
use std::sync::Arc;
use std::sync::atomic::{AtomicUsize, Ordering};

#[repr(align(128))]
struct Aligned(Arc<AtomicUsize>);

impl Drop for Aligned {
    fn drop(&mut self) {
        self.0.fetch_add(1, Ordering::Relaxed);
    }
}

#[test]
fn concurrent_retained_nodes_drop_once_after_the_last_owner() {
    let owner = StorageOwner::new();
    let drops = Arc::new(AtomicUsize::new(0));
    std::thread::scope(|scope| {
        for _ in 0..4 {
            scope.spawn(|| {
                for _ in 0..32 {
                    let value = owner.retain(Aligned(drops.clone()));
                    assert!(Arc::ptr_eq(&value.0, &drops));
                }
            });
        }
    });
    let last = owner.clone();
    drop(owner);
    assert_eq!(drops.load(Ordering::Relaxed), 0);
    drop(last);
    assert_eq!(drops.load(Ordering::Relaxed), 128);
}
