//! Anonymous memory that several threads fault at once, on Apple systems.
//!
//! The kernel backs one mapping with one VM object (of up to 128 MiB) and
//! takes the object's lock for every page it adds. Ten threads of an M4 fault
//! 128 MiB of one mapping in 11 ms, no sooner than one thread does; with an
//! object for every 2 MiB they take 4.6 ms, and half the system time.
#![cfg(target_vendor = "apple")]

/// The memory one object backs.
pub const PIECE: usize = 2 << 20;

/// The first of the tags that <mach/vm_statistics.h> leaves to applications.
const VM_MEMORY_APPLICATION_SPECIFIC_1: libc::c_int = 240;

/// Map `size` zeroed bytes, in place of whatever is mapped, as an object of
/// their own. `odd` differs between neighbours: the kernel joins adjacent
/// mappings with the same tag into one.
unsafe fn map(at: *mut u8, size: usize, odd: bool) -> bool {
    let tag = (VM_MEMORY_APPLICATION_SPECIFIC_1 + libc::c_int::from(odd)) << 24;
    let flags = libc::MAP_PRIVATE | libc::MAP_ANONYMOUS | libc::MAP_FIXED | libc::MAP_NORESERVE;
    // SAFETY: the caller owns the range and drops what it held.
    let mapped = unsafe { libc::mmap(at.cast(), size, libc::PROT_READ | libc::PROT_WRITE, flags, tag, 0) };
    mapped != libc::MAP_FAILED
}

/// Give a part of a reservation an object of its own. Returns whether it
/// did; the range cannot be used when it did not.
///
/// # Safety
/// The caller owns the page-aligned range, has not used it, and has given
/// neighbouring parts another `odd`.
pub unsafe fn separate(at: *mut u8, size: usize, odd: bool) -> bool {
    // SAFETY: the caller's contract.
    unsafe { map(at, size, odd) }
}

/// `size` zeroed bytes with an object for every [`PIECE`], or null.
pub fn allocate(size: usize) -> *mut u8 {
    let Some(whole) = bald_memory_advice::reservation::Reservation::anonymous(size) else {
        return std::ptr::null_mut();
    };
    for (index, at) in (0..size).step_by(PIECE).enumerate() {
        // SAFETY: the piece lies in the unused mapping `whole` owns.
        if !unsafe { map(whole.address().add(at), PIECE.min(size - at), index % 2 == 1) } {
            return std::ptr::null_mut();
        }
    }
    whole.into_raw()
}

/// Unmap what [`allocate`] returned for `size`.
///
/// # Safety
/// `at` came from `allocate(size)` and is not used again.
pub unsafe fn free(at: *mut u8, size: usize) {
    // SAFETY: the caller's contract.
    unsafe { libc::munmap(at.cast(), size) };
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn pieces_are_zeroed_writable_and_adjacent() {
        for size in [1, PIECE - 1, PIECE, 3 * PIECE + 5] {
            let at = allocate(size);
            assert!(!at.is_null());
            // SAFETY: a fresh allocation of `size` bytes that nothing else uses.
            let bytes = unsafe { std::slice::from_raw_parts_mut(at, size) };
            assert!(bytes.iter().all(|&byte| byte == 0));
            bytes.fill(7);
            assert!(bytes.iter().all(|&byte| byte == 7));
            // SAFETY: nothing uses the allocation again.
            unsafe { free(at, size) };
        }
    }
}
