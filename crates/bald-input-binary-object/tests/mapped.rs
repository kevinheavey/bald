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
    let mapped = mapped_binary_object(&storage, path, &input, true).expect("mapped");
    // Private (copied) bytes cannot be mapped again.
    assert!(mapped_binary_object(&storage, path, &payload, true).is_none());
    let copied = binary_object(&storage, path, &payload, true);
    assert_eq!(data_section(mapped), payload);
    assert_eq!(data_section(copied), payload);
    // Same header, symbols and strings; only the layout differs.
    assert_eq!(mapped[..16], copied[..16]);
}
