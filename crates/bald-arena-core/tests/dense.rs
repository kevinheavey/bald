#![cfg(all(target_os = "linux", target_arch = "x86_64"))]

use bald_arena_core::{AlignArena, StorageOwner};
use std::sync::atomic::{AtomicUsize, Ordering};

#[test]
fn dense_advice_is_limited_to_complete_aligned_pages() {
    let storage = StorageOwner::new();
    let arena = AlignArena::new();
    let page = 2 << 20;
    let budget = AtomicUsize::new(page * 2);
    let first = arena.alloc_dense(&storage, 8, &budget);
    first.copy_from_slice(&[3; 8]);
    assert_eq!(first.as_ptr() as usize % page, 0);
    assert_eq!(budget.load(Ordering::Relaxed), page);
    let second = arena.alloc_dense(&storage, 8, &budget);
    second.copy_from_slice(&[7; 8]);
    assert_eq!(budget.load(Ordering::Relaxed), page);
    assert_eq!(first, &[3; 8]);
    assert_eq!(second, &[7; 8]);
}
