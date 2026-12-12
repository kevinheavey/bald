//! The magazine allocator's size classes (`bald_bumpalloc`).

// Medium buffers share the advised magazines the exit discards in parallel
// (TensorFlow debug: -27% vs glibc's heaps). 64 MiB slowed godot debug 7%.
#[cfg(target_os = "linux")]
pub const MAGAZINE_LIMIT: usize = 32 << 20;
#[cfg(not(target_os = "linux"))]
pub const MAGAZINE_LIMIT: usize = 64 << 20;
/// 16-byte-step classes cover (0, 2 KiB]; power-of-two classes cover
/// (2 KiB, MAGAZINE_LIMIT]. Class 0 is unused (size 0 never reaches alloc).
pub const STEP_CLASSES: usize = 128; // 16, 32, ..., 2048
pub const NCLASS: usize = STEP_CLASSES + 1 + (MAGAZINE_LIMIT.trailing_zeros() as usize - 11);

/// Class index for a size in (0, MAGAZINE_LIMIT]. Bucket size for class c:
/// c <= 128 → c * 16; c > 128 → 1 << (c - 117) (4 KiB at c=129).
#[inline]
pub fn class_of(size: usize) -> usize {
    if size <= 2048 {
        (size + 15) >> 4
    } else {
        // 2049..=4096 → 129 (4 KiB), ..., 65537..=131072 → 134 (128 KiB)
        let bits = usize::BITS - (size - 1).leading_zeros(); // 12..=log2(MAGAZINE_LIMIT)
        STEP_CLASSES + (bits as usize) - 11
    }
}

#[inline]
pub fn bucket_size(class: usize) -> usize {
    if class <= STEP_CLASSES { class << 4 } else { 1 << (class - 117) }
}

#[test]
fn classes_round_trip() {
    for size in 1..=MAGAZINE_LIMIT - 1 {
        let c = class_of(size);
        assert!(bucket_size(c) >= size, "size {size} class {c}");
        assert!(c < NCLASS);
        if c > 1 {
            assert!(bucket_size(c - 1) < size, "size {size} class {c} too big");
        }
    }
    assert_eq!(class_of(16), 1);
    assert_eq!(class_of(2048), 128);
    assert_eq!(class_of(2049), 129);
    assert_eq!(bucket_size(129), 4096);
    assert_eq!(class_of(MAGAZINE_LIMIT - 1), NCLASS - 1);
    assert_eq!(bucket_size(NCLASS - 1), MAGAZINE_LIMIT);
}

#[cfg(kani)]
mod proofs;
