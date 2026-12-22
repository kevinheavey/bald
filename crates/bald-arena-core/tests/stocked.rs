//! Blocks that helper threads populated ahead of the link.
#![cfg(target_os = "linux")]
use bald_arena_core::{AlignArena, StorageOwner};
use bald_arena_stock::{SIZE, stock, take};
use std::time::{Duration, Instant};

#[test]
#[cfg_attr(miri, ignore = "Miri cannot trim a mapping")]
fn stocked_blocks_are_zeroed_owned_and_usable() {
    stock(1, 3);
    let deadline = Instant::now() + Duration::from_secs(30);
    for _ in 0..2 {
        let block = loop {
            if let Some(block) = take() {
                break block;
            }
            assert!(Instant::now() < deadline, "no block was stocked");
            std::thread::sleep(Duration::from_millis(1));
        };
        assert_eq!(block.size(), SIZE);
    }
    // The last block is normally ready now; without it the arena maps its own.
    std::thread::sleep(Duration::from_millis(100));
    let storage = StorageOwner::default();
    let arena = AlignArena::new();
    let bytes = arena.alloc(&storage, SIZE / 2);
    assert!(bytes.iter().all(|&byte| byte == 0));
    bytes.fill(1);
    assert!(arena.alloc(&storage, 64).iter().all(|&byte| byte == 0));
    assert!(bytes.iter().all(|&byte| byte == 1));
}
