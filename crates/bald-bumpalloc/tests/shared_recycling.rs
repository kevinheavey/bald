//! Large blocks freed on one worker serve other workers' smaller requests
//! and carve chunks. A separate process, so no concurrent test takes them.
#![cfg(target_os = "linux")]

use bald_bumpalloc::{Bump, prefer_huge_pages};
use bald_test_support_alloc::block::Block;
use std::alloc::Layout;

const MIB: usize = 1 << 20;

fn on_worker<T: Send + 'static>(work: impl FnOnce() -> T + Send + 'static) -> T {
    std::thread::spawn(work).join().unwrap()
}

fn alloc_filled(size: usize, byte: u8) -> Block<Bump> {
    let mut block = Block::new(&Bump, Layout::from_size_align(size, 16).unwrap());
    block.fill(byte);
    block
}

fn filled(block: &Block<Bump>, byte: u8) -> bool {
    block.prefix(block.layout().size()).iter().all(|&b| b == byte)
}

#[test]
fn freed_large_blocks_split_across_workers() {
    prefer_huge_pages();
    let original = on_worker(|| alloc_filled(16 * MIB, 1));
    let freed = original.as_ptr().addr();
    let within = |address: usize, size: usize| freed <= address && address + size <= freed + 16 * MIB;
    on_worker(move || drop(original));

    // Two workers' smaller blocks come out of the freed one, disjoint.
    let first = on_worker(|| alloc_filled(4 * MIB - 5, 2));
    let second = on_worker(|| alloc_filled(8 * MIB, 3));
    let four = first.as_ptr().addr();
    let eight = second.as_ptr().addr();
    assert!(within(four, 4 * MIB) && within(eight, 8 * MIB));
    assert!(four + 4 * MIB <= eight || eight + 8 * MIB <= four);

    // A fresh worker's first carve chunk comes from the remaining 4 MiB, and
    // its small allocations stay inside that chunk.
    let small = on_worker(|| (0..64).map(|i| alloc_filled(1000 + i, 4)).collect::<Vec<_>>());
    for block in &small {
        let address = block.as_ptr().addr();
        let size = block.layout().size();
        assert!(within(address, size));
        assert!(address + size <= four || four + 4 * MIB <= address);
        assert!(address + size <= eight || eight + 8 * MIB <= address);
        assert!(filled(block, 4));
    }
    assert!(filled(&first, 2) && filled(&second, 3));

    // Recycled blocks still honour zeroing.
    drop(first);
    let zeroed = on_worker(|| Block::zeroed(&Bump, Layout::from_size_align(3 * MIB, 16).unwrap()));
    assert_eq!(zeroed.as_ptr().addr(), four);
    assert!(filled(&zeroed, 0));
}
