/// Linux base page size in bytes, or zero if the query failed.
#[cfg(target_os = "linux")]
pub fn page_size() -> usize {
    use nix::unistd::{SysconfVar, sysconf};
    use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};

    // The size is constant. Concurrent first queries are harmless, and the
    // allocator can call this without locking or allocating.
    static PAGE: AtomicUsize = AtomicUsize::new(0);
    let cached = PAGE.load(Relaxed);
    if cached != 0 {
        return cached;
    }
    let Ok(Some(page)) = sysconf(SysconfVar::PAGE_SIZE) else {
        return 0;
    };
    let page = usize::try_from(page).unwrap_or(0);
    PAGE.store(page, Relaxed);
    page
}

/// Page ranges owned by read-only mappings, never crossing an unknown gap.
#[cfg(target_os = "linux")]
pub fn input_discard_chunks(mut ranges: Vec<(usize, usize)>, page: usize) -> Vec<(usize, usize)> {
    if let Some(page) = std::num::NonZeroUsize::new(page).filter(|p| p.is_power_of_two()) {
        ranges.sort_unstable_by_key(|&(start, _)| start);
        let mut merged = Vec::with_capacity(ranges.len());
        for range in ranges {
            merge_page_range(&mut merged, range, page);
        }
        ranges = merged;
    }
    ranges.into_iter().flat_map(discard_chunks).collect()
}

#[cfg(target_os = "linux")]
#[inline(always)]
fn merge_page_range(merged: &mut Vec<(usize, usize)>, (start, len): (usize, usize), page: std::num::NonZeroUsize) {
    if len == 0 || start % page != 0 {
        return;
    }
    let Some(end) = len.div_ceil(page.get()).checked_mul(page.get()).and_then(|len| start.checked_add(len)) else {
        return;
    };
    if let Some((base, bytes)) = merged.last_mut()
        && start <= *base + *bytes
    {
        *bytes = end.max(*base + *bytes) - *base;
    } else {
        merged.push((start, end - start));
    }
}

#[cfg(target_os = "linux")]
#[inline(always)]
fn discard_chunks((start, len): (usize, usize)) -> impl Iterator<Item = (usize, usize)> {
    // Keep enough independent work when one archive spans many GiB.
    const CHUNK: usize = 32 << 20;
    (0..len).step_by(CHUNK).map(move |offset| (start + offset, (len - offset).min(CHUNK)))
}

/// Map the pages under `bytes` into this process now, in one pass. Left to
/// first touch, many threads reading one mapping at random queue on its
/// page-table locks, and read a file that is not cached a page at a time.
pub fn populate_read(bytes: &[u8]) {
    #[cfg(target_os = "linux")]
    {
        let page = page_size();
        if !page.is_power_of_two() || bytes.is_empty() {
            return;
        }
        let start = bytes.as_ptr() as usize & !(page - 1);
        let len = bytes.as_ptr() as usize + bytes.len() - start;
        // SAFETY: populating changes no mapping and no byte; a range the
        // kernel will not populate is left as it was.
        if unsafe { libc::madvise(start as *mut _, len, libc::MADV_POPULATE_READ) } != 0 {
            // Kernels before 5.14 cannot: touch each page instead.
            for at in bytes.iter().step_by(page) {
                // SAFETY: `at` borrows a byte of the live slice.
                std::hint::black_box(unsafe { std::ptr::read_volatile(at) });
            }
        }
    }
    #[cfg(not(target_os = "linux"))]
    let _ = bytes;
}

#[cfg(all(test, target_os = "linux", target_pointer_width = "64"))]
mod tests;

#[cfg(kani)]
mod proofs;
