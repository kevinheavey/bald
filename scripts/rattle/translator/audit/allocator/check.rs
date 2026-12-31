//! The same allocator the release CLI registers in its root.
#[global_allocator]
static GLOBAL: bald_bumpalloc::Bump = bald_bumpalloc::Bump;

use super::{EntrySize, owner};
#[path = "host.rs"]
mod host;

unsafe extern "C" {
    fn bald_test_memory(op: u8, block: *mut u8, size: usize, align: usize, new_size: usize) -> *mut u8;
}

fn in_region(address: usize) {
    let (bottom, top) = bald_bumpalloc::carved_range().unwrap();
    assert!(bottom <= address && address < top);
}

pub fn allocations() {
    let mut input = vec![0x2008, 0x2000, 0x2000, 0x4000];
    let words = owner::Encoded::encode(&mut input, EntrySize(8));
    assert!(!words.is_empty());
    in_region(words.as_ref().as_ptr().addr());
    drop(words);
    assert!(host::bald_allocate(16, 3).is_null());
    // SAFETY: all test requests have power-of-two alignment. The successful
    // pointer is used exclusively until the next successful resize or free.
    unsafe {
        let null = std::ptr::null_mut();
        for align in [1, 8, 16, 64, 4096, 8192, 65536] {
            for size in [0, 1, 15, 16, 17, 2048, 2049, 8192, 131072, 262145] {
                let uninit = bald_test_memory(0, null, size, align, 0);
                assert!(!uninit.is_null() && uninit.addr().is_multiple_of(align));
                bald_test_memory(3, uninit, size, align, 0);
                let allocation = bald_test_memory(1, null, size, align, 0);
                assert!(!allocation.is_null() && allocation.addr().is_multiple_of(align));
                let bytes = std::slice::from_raw_parts_mut(allocation, size);
                assert!(bytes.iter().all(|&x| x == 0));
                for (index, x) in bytes.iter_mut().enumerate() {
                    *x = index.wrapping_add(17) as u8;
                }
                let failed = bald_test_memory(2, allocation, size, align, usize::MAX);
                assert!(failed.is_null());
                let intact = std::slice::from_raw_parts(allocation, size);
                assert!(intact.iter().enumerate().all(|(i, &x)| x == i.wrapping_add(17) as u8));
                let bigger = size + 237;
                let grown = bald_test_memory(2, allocation, size, align, bigger);
                assert!(!grown.is_null() && grown.addr().is_multiple_of(align));
                let prefix = std::slice::from_raw_parts(grown, size);
                assert!(prefix.iter().enumerate().all(|(i, &x)| x == i.wrapping_add(17) as u8));
                let smaller = size / 2;
                let shrunk = bald_test_memory(2, grown, bigger, align, smaller);
                assert!(!shrunk.is_null() && shrunk.addr().is_multiple_of(align));
                let kept = std::slice::from_raw_parts(shrunk, smaller);
                assert!(kept.iter().enumerate().all(|(i, &x)| x == i.wrapping_add(17) as u8));
                let empty = bald_test_memory(2, shrunk, smaller, align, 0);
                assert!(!empty.is_null() && empty.addr().is_multiple_of(align));
                bald_test_memory(3, empty, 0, align, 0);
            }
        }
    }
    println!("output is in the host magazine, 70 aligned allocation histories passed");
}
