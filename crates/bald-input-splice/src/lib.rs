//! Transcoded input images that do not copy their section contents.
//!
//! bald's parser reads only little-endian 64-bit ELF, so every 32-bit or
//! big-endian input is transcoded into an image that must stay one
//! self-contained byte slice: later stages, incremental relinks among them,
//! read `object.data` directly. Copying a whole input into that image costs
//! a page fault per 4 KiB of fresh memory; a CMake debug link for s390x or
//! i386 copied about 1.5 GB that way, most of the gap to Mold.
//!
//! On Linux an input that was mapped from its file (`MAP_SHARED`) is not
//! copied. The image is built in a fresh reservation: a writable prefix the
//! transcoder fills with the new ELF header, its rewritten tables and the
//! section header table, followed by the input's own file pages, mapped
//! again read-only with `mremap(old_size = 0)`, which duplicates a shared
//! mapping's pages. Sections the transcoder copies verbatim are then named
//! where they already are, at `content_offset() + their original offset`.
//!
//! Only inputs inside a mapping `note_shared_mapping` recorded qualify:
//! `mremap` refuses to duplicate a private mapping, and logs that it was
//! asked. Every image costs two kernel mappings (VMAs), so a process-wide
//! budget keeps links far from `vm.max_map_count`; past it, and for small
//! inputs, transcoders copy as before.

use bald_input_storage::LinkStorage;
use std::marker::PhantomData;

/// Inputs smaller than this are copied: two system calls and a separate
/// mapping cost more than faulting in a few pages.
pub const MINIMUM: usize = 256 << 10;

/// Record that `bytes` are a shared read-only mapping of an input file.
#[cfg(target_os = "linux")]
pub fn note_shared_mapping(bytes: &[u8]) {
    if bytes.len() >= MINIMUM {
        let start = bytes.as_ptr() as usize;
        linux::with_ranges(|ranges| ranges.push((start, start + bytes.len())));
    }
}

/// An image under construction: `prefix` is writable, and the input's bytes
/// follow at `content_offset`.
pub struct Spliced<'link> {
    base: *mut u8,
    prefix: usize,
    content: usize,
    len: usize,
    storage: PhantomData<&'link LinkStorage>,
}

impl<'link> Spliced<'link> {
    /// The writable, zeroed prefix: at least the length `splice` was asked
    /// for, rounded up to whole pages.
    pub fn prefix(&mut self) -> &mut [u8] {
        // SAFETY: `prefix` bytes of fresh anonymous memory at `base`, which
        // the link storage retains and nothing else references yet.
        unsafe { std::slice::from_raw_parts_mut(self.base, self.prefix) }
    }

    /// Where the input's first byte is in the image.
    pub fn content_offset(&self) -> usize {
        self.content
    }

    /// The finished image: the prefix, then the input.
    pub fn finish(self) -> &'link [u8] {
        // SAFETY: the reservation spans `len` bytes and lives as long as the
        // link storage; from here on it is only read.
        unsafe { std::slice::from_raw_parts(self.base, self.len) }
    }
}

/// Reserve an image of a `prefix_len`-byte prefix followed by `data`'s own
/// pages, or `None` when `data` must be copied instead.
pub fn splice<'link>(storage: &'link LinkStorage, prefix_len: usize, data: &[u8]) -> Option<Spliced<'link>> {
    #[cfg(target_os = "linux")]
    {
        linux::splice(storage, prefix_len, data)
    }
    #[cfg(not(target_os = "linux"))]
    {
        let _ = (storage, prefix_len, data);
        None
    }
}

#[cfg(target_os = "linux")]
mod linux {
    use super::{MINIMUM, Spliced};
    use bald_input_storage::LinkStorage;
    use bald_par::{Mutex, Once};
    use std::marker::PhantomData;
    use std::sync::atomic::{AtomicIsize, Ordering};

    static RANGES: Mutex<Vec<(usize, usize)>> = Mutex::new(Vec::new());

    pub(super) fn with_ranges<R>(f: impl FnOnce(&mut Vec<(usize, usize)>) -> R + Send) -> R {
        RANGES.with(f)
    }

    /// Images this process may still splice: a quarter of the kernel's
    /// mapping limit, at two mappings each.
    fn budget() -> &'static AtomicIsize {
        static BUDGET: Once<AtomicIsize> = Once::new();
        BUDGET.get_or_init(|| {
            let limit = std::fs::read_to_string("/proc/sys/vm/max_map_count")
                .ok()
                .and_then(|text| text.trim().parse::<isize>().ok())
                .unwrap_or(65_530);
            AtomicIsize::new(limit / 8)
        })
    }

    pub(super) fn splice<'link>(storage: &'link LinkStorage, prefix_len: usize, data: &[u8]) -> Option<Spliced<'link>> {
        let start = data.as_ptr() as usize;
        let end = start.checked_add(data.len())?;
        if data.len() < MINIMUM || !with_ranges(|ranges| ranges.iter().any(|&(from, to)| from <= start && end <= to)) {
            return None;
        }
        // Validate the whole layout before consuming a mapping slot.
        let page = std::num::NonZeroUsize::new(bald_memory_advice::pages::page_size())?.get();
        let delta = start % page;
        let tail = delta.checked_add(data.len())?.checked_next_multiple_of(page)?;
        let prefix = prefix_len.max(1).checked_next_multiple_of(page)?;
        let total = prefix.checked_add(tail)?;
        if total > isize::MAX as usize {
            return None;
        }
        let budget = budget();
        if budget.fetch_sub(1, Ordering::Relaxed) <= 0 {
            budget.fetch_add(1, Ordering::Relaxed);
            return None;
        }
        // SAFETY: a new private anonymous reservation, owned here.
        let base = unsafe {
            libc::mmap(
                std::ptr::null_mut(),
                total,
                libc::PROT_READ | libc::PROT_WRITE,
                libc::MAP_PRIVATE | libc::MAP_ANONYMOUS,
                -1,
                0,
            )
        };
        if base == libc::MAP_FAILED {
            budget.fetch_add(1, Ordering::Relaxed);
            return None;
        }
        let base = base.cast::<u8>();
        // SAFETY: `start - delta` is the page holding `data`'s first byte,
        // inside a recorded shared mapping that `data` keeps alive; the new
        // mapping replaces the reservation's tail, which this function owns.
        let mapped = unsafe {
            libc::mremap(
                (start - delta) as *mut libc::c_void,
                0,
                tail,
                libc::MREMAP_MAYMOVE | libc::MREMAP_FIXED,
                base.add(prefix).cast::<libc::c_void>(),
            )
        };
        if mapped == libc::MAP_FAILED {
            // SAFETY: the reservation made above, not yet shared.
            unsafe { libc::munmap(base.cast(), total) };
            budget.fetch_add(1, Ordering::Relaxed);
            return None;
        }
        // SAFETY: the whole reservation, uniquely owned, passes to the
        // storage, which unmaps it when the link's data goes.
        storage.retain_mapping(unsafe { bald_arena_core::Mapping::new(base, total, 0) });
        Some(Spliced { base, prefix, content: prefix + delta, len: prefix + delta + data.len(), storage: PhantomData })
    }
}

#[cfg(all(test, target_os = "linux"))]
mod tests;
