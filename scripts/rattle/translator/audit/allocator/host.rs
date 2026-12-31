//! Export the host's actual global allocator, including aligned and
//! zero-length requests. Only nonzero layouts reach GlobalAlloc.
use std::alloc::{Layout, alloc, alloc_zeroed, dealloc, realloc};
use std::ptr::null_mut;

fn reserve(size: usize, align: usize, zeroed: bool) -> *mut u8 {
    let Ok(layout) = Layout::from_size_align(size, align) else {
        return null_mut();
    };
    if size == 0 {
        return layout.dangling_ptr().as_ptr();
    }
    // SAFETY: a validated nonzero layout. Null means allocation failed.
    unsafe { if zeroed { alloc_zeroed(layout) } else { alloc(layout) } }
}

#[unsafe(no_mangle)]
pub extern "C" fn bald_allocate(size: usize, align: usize) -> *mut u8 {
    reserve(size, align, false)
}

#[unsafe(no_mangle)]
pub extern "C" fn bald_zeroed(size: usize, align: usize) -> *mut u8 {
    reserve(size, align, true)
}

/// # Safety
/// The original pointer is a live exclusive block of the given shape
/// from this host. Null leaves that allocation intact.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn bald_resize(block: *mut u8, size: usize, new_size: usize, align: usize) -> *mut u8 {
    let Ok(new) = Layout::from_size_align(new_size, align) else {
        return null_mut();
    };
    if size == 0 {
        return reserve(new_size, align, false);
    }
    let Ok(old) = Layout::from_size_align(size, align) else {
        std::process::abort();
    };
    if new_size == 0 {
        // SAFETY: the caller is relinquishing this nonzero allocation.
        unsafe { dealloc(block, old) };
        return new.dangling_ptr().as_ptr();
    }
    // SAFETY: both sizes are nonzero, old is the exact layout and
    // Layout checked that new_size rounded up to align fits in isize.
    unsafe { realloc(block, old, new_size) }
}

/// # Safety
/// One release per live block returned by this host, with its full layout.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn bald_free(block: *mut u8, size: usize, align: usize) {
    if size != 0 {
        let Ok(layout) = Layout::from_size_align(size, align) else {
            std::process::abort();
        };
        // SAFETY: this is the corresponding allocation, fully relinquished.
        unsafe { dealloc(block, layout) }
    }
}
