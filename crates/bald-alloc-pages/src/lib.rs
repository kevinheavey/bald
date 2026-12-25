use std::alloc::{GlobalAlloc, Layout, System};
#[cfg(windows)]
pub mod prefault;
#[cfg(windows)]
mod reuse;
#[cfg(windows)]
pub mod run;
pub mod system_heap;
#[cfg(any(windows, target_os = "linux"))]
use std::sync::atomic::Ordering;

/// Per-thread carve size. Big enough that the shared `fetch_add` is rare,
/// small enough that idle worker threads don't strand much.
pub const CHUNK: usize = 1 << 21;
/// Default cutoff for the outside-region allocator.
#[cfg(windows)]
pub const SYS_BIG: usize = 2 << 20;
#[cfg(not(windows))]
pub const SYS_BIG: usize = 128 << 10;
pub const PAGE: usize = 4096;

#[cfg(target_os = "linux")]
pub static PREFER_HUGE_PAGES: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);

// Large-page allocation may succeed but take milliseconds per magazine under
// file-cache pressure. Stop asking after accumulated allocation cost becomes
// excessive; retain acquired memory and use ordinary pages for later requests.
// This is shared across both routes, with no lock around the OS allocator.
#[cfg(windows)]
pub static LARGE_PAGES_SLOW: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);
#[cfg(windows)]
pub static LARGE_PAGE_NANOS: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
#[cfg(windows)]
pub static LARGE_PAGE_MIB: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);

#[cfg(windows)]
#[derive(Debug, PartialEq, Eq)]
pub enum LargePageError {
    Busy,
    AddressConflict,
    Unavailable,
}

#[cfg(windows)]
#[derive(Clone, Copy, Debug)]
pub struct LargePageMinimum(std::num::NonZeroUsize);

#[cfg(windows)]
impl LargePageMinimum {
    pub fn new(size: usize) -> Option<Self> {
        size.is_power_of_two().then(|| Self(std::num::NonZeroUsize::new(size).unwrap()))
    }
    pub fn bytes(self) -> usize {
        self.0.get()
    }
    fn round(self, size: usize) -> Option<usize> {
        let mask = self.bytes() - 1;
        size.checked_add(mask).map(|n| n & !mask)
    }
}

/// Whether a large-page request is in flight.
#[cfg(windows)]
static IN_FLIGHT: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);

/// Why this process has no large pages, once [`large_page_minimum`] has
/// looked: 0 while it has them or has not looked.
#[cfg(windows)]
static LARGE_PAGES_OFF: std::sync::atomic::AtomicU8 = std::sync::atomic::AtomicU8::new(0);
#[cfg(windows)]
const OFF_DISABLED: u8 = 1;
#[cfg(windows)]
const OFF_UNSUPPORTED: u8 = 2;
#[cfg(windows)]
const OFF_NO_RIGHT: u8 = 3;

/// For `--stats`: why large pages are off, if they are.
#[cfg(windows)]
pub fn large_pages_off_reason() -> Option<&'static str> {
    match LARGE_PAGES_OFF.load(Ordering::Relaxed) {
        OFF_DISABLED => Some("BALD_LARGE_PAGES=0"),
        OFF_UNSUPPORTED => Some("the system has none"),
        // Held by the account but not this token, or not granted at all: a
        // Basic User token (`runas /trustlevel:0x20000`) of an account holding
        // it had none.
        OFF_NO_RIGHT => Some("this process lacks the Lock pages in memory right"),
        _ => None,
    }
}

/// The `--stats` line on large pages: what the link acquired, or why it
/// had none, and what the helper faulted in without them.
#[cfg(windows)]
pub fn large_page_stats() -> String {
    let prefaulted = prefault::FAULTED.load(Ordering::Relaxed) >> 20;
    if let Some(reason) = large_pages_off_reason() {
        return format!("large pages: off ({reason}); prefaulted {prefaulted} MiB");
    }
    let (mib, ms, slow) = large_page_report();
    let slow = if slow { " (then too slow: stopped)" } else { "" };
    format!("large pages: {mib} MiB in {ms:.1} ms{slow}; prefaulted {prefaulted} MiB")
}

/// For `--stats`: the MiB of large pages acquired, the milliseconds spent
/// acquiring them, and whether later requests gave up on them as too slow.
#[cfg(windows)]
pub fn large_page_report() -> (u64, f64, bool) {
    (
        LARGE_PAGE_MIB.load(Ordering::Relaxed),
        LARGE_PAGE_NANOS.load(Ordering::Relaxed) as f64 / 1e6,
        LARGE_PAGES_SLOW.load(Ordering::Relaxed),
    )
}

/// Reserve large pages at the requested address, or let Windows choose when zero.
#[cfg(windows)]
pub fn allocate_large_pages(base: usize, size: usize) -> Result<std::ptr::NonNull<std::ffi::c_void>, LargePageError> {
    use windows_sys::Win32::{
        Foundation::{ERROR_BUSY, ERROR_INVALID_ADDRESS},
        System::Memory::{MEM_COMMIT, MEM_LARGE_PAGES, MEM_RESERVE, PAGE_READWRITE, VirtualAlloc},
    };
    // One request at a time. Windows zeroes (and, with physical memory
    // fragmented, first gathers) a large page in the requesting thread, at
    // about 25 GB/s from one thread on a Ryzen 7700X, but a request can take
    // 30-40 ms instead, once in every few GB even on an idle host, and on a
    // busy one most do. When every worker asked at once, all of them stalled
    // in such calls before any finished and the budget below saw them: on
    // that host Clang's link spent up to 45 s of thread time in them and took
    // 15% longer in the median than with no large pages at all; a Chromium
    // link on a 48-thread EPYC spent 119 s in them. A request
    // that finds another in flight waits for it only briefly, then takes
    // ordinary pages this once, so at most the one thread inside the call
    // stalls.
    let mut waited = None;
    loop {
        if LARGE_PAGES_SLOW.load(Ordering::Relaxed) {
            return Err(LargePageError::Unavailable);
        }
        if IN_FLIGHT.compare_exchange(false, true, Ordering::Acquire, Ordering::Relaxed).is_ok() {
            break;
        }
        let since = *waited.get_or_insert_with(std::time::Instant::now);
        if since.elapsed() > std::time::Duration::from_millis(1) {
            return Err(LargePageError::Busy);
        }
        // Neither allocates nor blocks.
        std::thread::yield_now();
    }
    let start = std::time::Instant::now();
    let address = unsafe {
        VirtualAlloc(
            std::ptr::with_exposed_provenance(base),
            size,
            MEM_RESERVE | MEM_COMMIT | MEM_LARGE_PAGES,
            PAGE_READWRITE,
        )
    };
    // Preserve address-collision errors across timing: the sparse arena must
    // never commit an unrelated reservation after a failed large-page request.
    let result = std::ptr::NonNull::new(address).ok_or_else(|| {
        match std::io::Error::last_os_error().raw_os_error().unwrap() as u32 {
            ERROR_BUSY => LargePageError::Busy,
            ERROR_INVALID_ADDRESS => LargePageError::AddressConflict,
            _ => LargePageError::Unavailable,
        }
    });
    // Isolated slow calls also occur in otherwise fast Clang/LLD links. Use
    // cumulative time relative to acquired memory, allowing 64 ms of initial
    // slack plus 0.15 ms/MiB. Publish byte credit before elapsed cost.
    let mib = if address.is_null() { 0 } else { size.div_ceil(1 << 20) as u64 };
    LARGE_PAGE_MIB.fetch_add(mib, Ordering::Relaxed);
    let nanos = start.elapsed().as_nanos() as u64;
    let all_nanos = LARGE_PAGE_NANOS.fetch_add(nanos, Ordering::AcqRel) + nanos;
    let all_mib = LARGE_PAGE_MIB.load(Ordering::Relaxed);
    IN_FLIGHT.store(false, Ordering::Release);
    if all_nanos as u128 > 64_000_000 + all_mib as u128 * 150_000 {
        LARGE_PAGES_SLOW.store(true, Ordering::Relaxed);
    }
    result
}

/// Set when a large buffer could not have large pages: later ones take
/// ordinary pages without asking.
#[cfg(windows)]
static LARGE_PAGES_FAILED: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);

/// Take ordinary pages for every later large-page request, as once large
/// pages prove too slow (which also reuses freed large buffers), and fault
/// nothing in ahead. For a link that starts in a saturated build: its large
/// pages and the helper's faulting, both memory traffic, slowed the
/// compilers beside it more than they sped it up.
#[cfg(windows)]
pub fn prefer_ordinary_pages() {
    LARGE_PAGES_SLOW.store(true, Ordering::Relaxed);
    prefault::disable();
}

/// Whether new large buffers take ordinary pages: large pages are off, too
/// slow, or failed. They then reuse freed buffers (`reuse`), large-page ones
/// included, rather than fault fresh pages in.
#[cfg(windows)]
#[inline]
fn ordinary_pages() -> bool {
    large_page_minimum().is_none()
        || LARGE_PAGES_SLOW.load(Ordering::Relaxed)
        || LARGE_PAGES_FAILED.load(Ordering::Relaxed)
}

#[cfg(windows)]
#[inline]
pub fn virtual_layout(layout: Layout) -> bool {
    layout.size() >= SYS_BIG && layout.align() <= PAGE
}

/// Reuse the account's existing lock-memory right when available. This changes
/// only the current process token, never machine/account policy. The Win32 calls
/// and OnceLock initializer must not allocate through the global allocator.
#[cfg(windows)]
pub fn large_page_minimum() -> Option<LargePageMinimum> {
    use windows_sys::Win32::{
        Foundation::{CloseHandle, ERROR_SUCCESS, GetLastError},
        Security::{
            AdjustTokenPrivileges, LookupPrivilegeValueW, SE_LOCK_MEMORY_NAME, SE_PRIVILEGE_ENABLED,
            TOKEN_ADJUST_PRIVILEGES, TOKEN_PRIVILEGES, TOKEN_QUERY,
        },
        System::{
            Memory::GetLargePageMinimum,
            Threading::{GetCurrentProcess, OpenProcessToken},
        },
    };
    #[expect(
        clippy::disallowed_types,
        reason = "the global allocator calls in: it runs no parallel work and cannot depend on bald-par"
    )]
    static MINIMUM: std::sync::OnceLock<Option<LargePageMinimum>> = std::sync::OnceLock::new();
    *MINIMUM.get_or_init(|| unsafe {
        let off = |reason| {
            LARGE_PAGES_OFF.store(reason, Ordering::Relaxed);
            None
        };
        if bald_env::large_pages_disabled() {
            return off(OFF_DISABLED);
        }
        let Some(size) = LargePageMinimum::new(GetLargePageMinimum()) else {
            return off(OFF_UNSUPPORTED);
        };
        let mut token = std::ptr::null_mut();
        if OpenProcessToken(GetCurrentProcess(), TOKEN_ADJUST_PRIVILEGES | TOKEN_QUERY, &mut token) == 0 {
            return off(OFF_NO_RIGHT);
        }
        let mut privileges = TOKEN_PRIVILEGES { PrivilegeCount: 1, ..Default::default() };
        privileges.Privileges[0].Attributes = SE_PRIVILEGE_ENABLED;
        let found =
            LookupPrivilegeValueW(std::ptr::null(), SE_LOCK_MEMORY_NAME, &mut privileges.Privileges[0].Luid) != 0;
        let enabled = found
            && AdjustTokenPrivileges(token, 0, &privileges, 0, std::ptr::null_mut(), std::ptr::null_mut()) != 0
            && GetLastError() == ERROR_SUCCESS;
        CloseHandle(token);
        if enabled { Some(size) } else { off(OFF_NO_RIGHT) }
    })
}

/// Whether one large-page request of `size` bytes, at the rate this
/// process's large pages have come so far, would take over 16 ms. Windows
/// zeroes and gathers them on the asking thread alone, while a buffer of
/// 64 MiB or more is one the workers fill together, faulting ordinary pages
/// in parallel: a Chromium link at 70 µs/MiB spent 300 and 100 ms on one
/// CPU acquiring its PDB index's two such buffers while the workers waited.
#[cfg(windows)]
fn predicted_slow(size: usize) -> bool {
    let mib = LARGE_PAGE_MIB.load(Ordering::Relaxed);
    let nanos = LARGE_PAGE_NANOS.load(Ordering::Relaxed);
    size >= 64 << 20 && mib >= 64 && u128::from(nanos) * (size >> 20) as u128 / u128::from(mib) > 16_000_000
}

#[cfg(windows)]
pub fn try_large_pages(size: usize, minimum: LargePageMinimum) -> Result<std::ptr::NonNull<u8>, LargePageError> {
    if size < SYS_BIG {
        return Err(LargePageError::Unavailable);
    }
    let rounded = minimum.round(size).ok_or(LargePageError::Unavailable)?;
    if predicted_slow(rounded) {
        return Err(LargePageError::Busy);
    }
    allocate_large_pages(0, rounded).map(std::ptr::NonNull::cast)
}

/// Large Windows buffers have independent page reservations. This avoids NT
/// heap serialization when parallel link phases allocate/free large arrays,
/// and uses the OS zero-page guarantee for alloc_zeroed without a second fill.
/// Without large pages, freed buffers are kept for reuse instead (see
/// `reuse`), and a reused one is filled when the caller asks for zeroes.
/// The layout predicate is also the deallocation tag: never fall back to HeapAlloc
/// for a matching layout if VirtualAlloc fails.
#[inline]
/// # Safety
/// The layout must have nonzero size, as required by GlobalAlloc.
pub unsafe fn outside_alloc<const ZEROED: bool>(layout: Layout) -> *mut u8 {
    #[cfg(windows)]
    if virtual_layout(layout) {
        use windows_sys::Win32::System::Memory::{MEM_COMMIT, MEM_RESERVE, PAGE_READWRITE, VirtualAlloc};
        if ordinary_pages()
            && let Some(kept) = reuse::take(layout.size())
        {
            if ZEROED {
                // SAFETY: the kept buffer holds at least layout.size() bytes.
                unsafe { std::ptr::write_bytes(kept, 0, layout.size()) };
            }
            return kept;
        }
        if !LARGE_PAGES_FAILED.load(Ordering::Relaxed) {
            match large_page_minimum()
                .ok_or(LargePageError::Unavailable)
                .and_then(|minimum| try_large_pages(layout.size(), minimum))
            {
                Ok(large) => return large.as_ptr(),
                Err(LargePageError::Busy | LargePageError::AddressConflict) => {}
                Err(LargePageError::Unavailable) => LARGE_PAGES_FAILED.store(true, Ordering::Relaxed),
            }
        }
        return unsafe {
            VirtualAlloc(std::ptr::null(), layout.size(), MEM_RESERVE | MEM_COMMIT, PAGE_READWRITE).cast()
        };
    }
    #[cfg(target_vendor = "apple")]
    if in_pieces(layout) {
        return bald_vm_objects::allocate(layout.size());
    }
    let ptr = unsafe { if ZEROED { System.alloc_zeroed(layout) } else { System.alloc(layout) } };
    #[cfg(target_os = "linux")]
    if !ptr.is_null() && layout.size() >= CHUNK && PREFER_HUGE_PAGES.load(Ordering::Relaxed) {
        advise_heap_pages(ptr, layout.size());
    }
    ptr
}

/// Whether a buffer is mapped in pieces that threads can fault at once
/// (`bald_vm_objects`): large enough for several of them.
#[cfg(target_vendor = "apple")]
#[inline]
fn in_pieces(layout: Layout) -> bool {
    layout.size() >= 2 * bald_vm_objects::PIECE && layout.align() <= PAGE
}

#[cfg(target_os = "linux")]
#[inline(never)]
fn advise_heap_pages(ptr: *mut u8, size: usize) {
    // SAFETY: a live allocation System owns; the advice never discards or
    // writes data.
    unsafe {
        bald_memory_advice::large_heap_within(ptr, size, PAGE);
    }
}

#[inline]
/// # Safety
/// The pointer must be a live allocation from outside_alloc with this layout.
pub unsafe fn outside_dealloc(ptr: *mut u8, layout: Layout) {
    #[cfg(windows)]
    if virtual_layout(layout) {
        use windows_sys::Win32::System::Memory::{MEM_RELEASE, VirtualFree};
        if ordinary_pages() && reuse::keep(ptr) {
            return;
        }
        unsafe {
            VirtualFree(ptr.cast(), 0, MEM_RELEASE);
        }
        return;
    }
    #[cfg(target_vendor = "apple")]
    if in_pieces(layout) {
        // SAFETY: outside_alloc mapped a layout of this size.
        return unsafe { bald_vm_objects::free(ptr, layout.size()) };
    }
    unsafe {
        System.dealloc(ptr, layout);
    }
}

#[inline]
/// # Safety
/// The pointer and layout must describe a live outside_alloc allocation;
/// new_size must be nonzero and fit a Layout with the same alignment.
pub unsafe fn outside_realloc(ptr: *mut u8, layout: Layout, new_size: usize) -> *mut u8 {
    #[cfg(any(windows, target_vendor = "apple"))]
    {
        let new_layout = unsafe { Layout::from_size_align_unchecked(new_size, layout.align()) };
        #[cfg(windows)]
        let moves = virtual_layout(layout) || virtual_layout(new_layout);
        #[cfg(target_vendor = "apple")]
        let moves = in_pieces(layout) || in_pieces(new_layout);
        if moves {
            let next = unsafe { outside_alloc::<false>(new_layout) };
            if !next.is_null() {
                unsafe {
                    std::ptr::copy_nonoverlapping(ptr, next, layout.size().min(new_size));
                    outside_dealloc(ptr, layout);
                }
            }
            return next;
        }
    }
    let ptr = unsafe { System.realloc(ptr, layout, new_size) };
    #[cfg(target_os = "linux")]
    if !ptr.is_null() && new_size >= CHUNK && PREFER_HUGE_PAGES.load(Ordering::Relaxed) {
        advise_heap_pages(ptr, new_size);
    }
    ptr
}
