//! Windows without large pages: keep freed large buffers for the next large
//! allocation.
//!
//! Each buffer of [`crate::SYS_BIG`] or more is its own VirtualAlloc
//! reservation, and links free most of them before a later phase asks for
//! more (DuckDB's link allocated 3.4 GiB of them, at most 3.2 GiB committed
//! in all). Released to the OS, each later buffer is fresh demand-zero pages
//! that fault in 4 KiB at a time, and many threads faulting at once contend
//! in the memory manager; releasing 4 KiB pages is slow too. Reuse costs a
//! fill only where the caller asked for zeroes. Without large pages it made
//! links 2-5% faster (Godot 1.05 to 0.99 s, Clang 0.94 to 0.90), for up to
//! [`BUDGET`] more peak commit. With large pages a fresh buffer is cheap and
//! the fill is not: reuse made links 1-2% slower, so they do not use it until
//! large pages prove too slow or fail.
//!
//! Holds at most [`SLOTS`] buffers and [`BUDGET`] bytes; past either, freed
//! buffers go back to the OS as before. Nothing here allocates: the global
//! allocator calls in, and std's Mutex is an SRW lock on Windows.

#![expect(
    clippy::disallowed_types,
    reason = "the global allocator calls in: it runs no parallel work and cannot depend on bald-par"
)]

use std::sync::Mutex;

const SLOTS: usize = 64;
/// Bytes of freed buffers kept committed for reuse. Against 1 GiB, 256 MiB
/// took Clang's, DuckDB's and Blender's peak commit down 310-510 MiB, with
/// link times within 2% (medians of 6 rounds; no cache was 2-11% slower,
/// 128 MiB up to 4%): the buffers a link reuses are mostly its recent ones.
const BUDGET: usize = 256 << 20;

#[derive(Clone, Copy)]
struct Block {
    address: usize,
    size: usize,
}

struct Cache {
    blocks: [Block; SLOTS],
    len: usize,
    bytes: usize,
}

static CACHE: Mutex<Cache> = Mutex::new(Cache { blocks: [Block { address: 0, size: 0 }; SLOTS], len: 0, bytes: 0 });

fn lock() -> std::sync::MutexGuard<'static, Cache> {
    CACHE.lock().unwrap_or_else(|poisoned| poisoned.into_inner())
}

/// A kept buffer of at least `size` bytes, and at most a quarter more so a
/// small request does not take a buffer a larger one could have used.
pub fn take(size: usize) -> Option<*mut u8> {
    let limit = size.saturating_add(size / 4);
    let mut cache = lock();
    let len = cache.len;
    let best =
        (0..len).filter(|&i| (size..=limit).contains(&cache.blocks[i].size)).min_by_key(|&i| cache.blocks[i].size)?;
    let block = cache.blocks[best];
    cache.blocks[best] = cache.blocks[len - 1];
    cache.len -= 1;
    cache.bytes -= block.size;
    Some(block.address as *mut u8)
}

/// Keep the buffer at `address` (the base of its own reservation) for reuse,
/// or return false when it must go back to the OS.
pub fn keep(address: *mut u8) -> bool {
    use windows_sys::Win32::System::Memory::{MEM_COMMIT, MEMORY_BASIC_INFORMATION, VirtualQuery};
    let mut info: MEMORY_BASIC_INFORMATION = unsafe { std::mem::zeroed() };
    // SAFETY: queries a live allocation of this process into a local record.
    let filled = unsafe { VirtualQuery(address.cast(), &mut info, std::mem::size_of_val(&info)) };
    // The whole reservation must be one committed region starting here, as
    // outside_alloc made it; anything else is left to VirtualFree.
    if filled == 0 || info.AllocationBase != address.cast() || info.State != MEM_COMMIT {
        return false;
    }
    let size = info.RegionSize;
    let mut cache = lock();
    if cache.len == SLOTS || cache.bytes + size > BUDGET {
        return false;
    }
    let len = cache.len;
    cache.blocks[len] = Block { address: address as usize, size };
    cache.len += 1;
    cache.bytes += size;
    true
}

#[cfg(test)]
mod tests {
    use windows_sys::Win32::System::Memory::{
        MEM_COMMIT, MEM_RELEASE, MEM_RESERVE, PAGE_READWRITE, VirtualAlloc, VirtualFree,
    };

    fn buffer(size: usize) -> *mut u8 {
        // SAFETY: a fresh private reservation, released by the caller.
        unsafe { VirtualAlloc(std::ptr::null(), size, MEM_RESERVE | MEM_COMMIT, PAGE_READWRITE).cast() }
    }

    #[test]
    fn kept_buffers_serve_requests_that_fit_closely() {
        const MIB: usize = 1 << 20;
        let kept = buffer(8 * MIB);
        assert!(super::keep(kept));
        // Too large, or small enough to waste most of it: not served.
        assert_eq!(super::take(8 * MIB + 1), None);
        assert_eq!(super::take(6 * MIB), None);
        assert_eq!(super::take(7 * MIB), Some(kept));
        assert_eq!(super::take(7 * MIB), None);
        // Only a reservation's base, wholly committed, is kept.
        let partial = buffer(4 * MIB);
        // SAFETY: an address inside the live reservation above.
        assert!(!super::keep(unsafe { partial.add(MIB) }));
        for address in [kept, partial] {
            // SAFETY: both are reservations made above and no longer kept.
            unsafe { VirtualFree(address.cast(), 0, MEM_RELEASE) };
        }
    }
}
