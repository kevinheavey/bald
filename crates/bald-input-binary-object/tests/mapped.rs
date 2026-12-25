//! Mapping a binary input needs Linux's mapped-input support.
#![cfg(target_os = "linux")]

use bald_binary_read::endian::{ByteOrder, Le};
use bald_input_binary_object::{binary_object, mapped_binary_object};
use bald_input_storage::LinkStorage;
use std::io::Write;

/// The `.data` section's bytes in `object`.
fn data_section(object: &[u8]) -> &[u8] {
    let shoff = Le::get_at::<u64>(object, 40) as usize;
    let header = shoff + 64;
    let offset = Le::get_at::<u64>(object, header + 24) as usize;
    let size = Le::get_at::<u64>(object, header + 32) as usize;
    &object[offset..offset + size]
}

#[test]
fn mapped_data_matches_the_copied_object() {
    let storage = LinkStorage::new();
    let payload: Vec<u8> = (0..10_000u32).map(|i| (i * 7) as u8).collect();
    let mut file = tempfile::tempfile().unwrap();
    file.write_all(&payload).unwrap();
    // SAFETY: the test's own temporary file, which nothing else changes.
    let input = unsafe { memmap2::Mmap::map(&file) }.unwrap();
    let path = std::path::Path::new("dir/blob.bin");
    let mapped = mapped_binary_object(&storage, path, &input).expect("mapped");
    // Private (copied) bytes cannot be mapped again.
    assert!(mapped_binary_object(&storage, path, &payload).is_none());
    let copied = binary_object(&storage, path, &payload);
    assert_eq!(data_section(mapped), payload);
    assert_eq!(data_section(copied), payload);
    // Same header, symbols and strings; only the layout differs.
    assert_eq!(mapped[..16], copied[..16]);
}

/// Bytes that no file backs are refused, by a call that has unmapped the place it was given by then. Another thread's new
/// mapping can be there when this gives up, and has to stay.
#[test]
fn a_refused_input_leaves_other_threads_mappings_alone() {
    let page = page_size();
    let private = memmap2::MmapMut::map_anon(page * 4).unwrap();
    let done = std::sync::atomic::AtomicBool::new(false);
    std::thread::scope(|scope| {
        for _ in 0..4 {
            scope.spawn(|| {
                while !done.load(std::sync::atomic::Ordering::Relaxed) {
                    // Lost pages end the test with a signal.
                    let mut own = memmap2::MmapMut::map_anon(page * 3).unwrap();
                    own.fill(1);
                    std::thread::yield_now();
                    assert!(own.iter().all(|&byte| byte == 1));
                }
            });
        }
        let storage = LinkStorage::new();
        for _ in 0..20_000 {
            assert!(mapped_binary_object(&storage, std::path::Path::new("blob"), &private).is_none());
        }
        done.store(true, std::sync::atomic::Ordering::Relaxed);
    });
}

fn page_size() -> usize {
    // SAFETY: asks for a constant of the system.
    usize::try_from(unsafe { libc::sysconf(libc::_SC_PAGESIZE) }).unwrap()
}
