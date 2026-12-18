/// Reuse large heap buffers until process exit. Embedded links leave their
/// host's allocator settings alone.
#[inline]
pub fn retain_buffers() {
    #[cfg(all(target_os = "linux", target_env = "gnu"))]
    unsafe {
        libc::mallopt(libc::M_MMAP_THRESHOLD, 1 << 30);
        libc::mallopt(libc::M_TRIM_THRESHOLD, i32::MAX);
    }
}

/// Retain the measured policy for Rust's native-object worker phases.
/// Rust's magazine allocator handles frequent small allocations, so one
/// system arena avoids per-worker heap reservations and TLB shootdowns.
/// Wasm callers must first rule out parallel LLVM, including lazy bitcode:
/// LLVM allocates through malloc concurrently and needs independent arenas. Choose
/// this before workers start: glibc caches its arena limit, so changing
/// mallopt later cannot reliably undo a limit.
#[inline]
pub fn limit_native_arenas() {
    #[cfg(all(target_os = "linux", target_env = "gnu"))]
    unsafe {
        libc::mallopt(libc::M_ARENA_MAX, 1);
    }
}

/// Undo [`limit_native_arenas`] in a process forked to run LLVM (an LTO
/// plugin host): glibc's default limit, eight arenas per CPU. Call before
/// that process starts threads. A ThinLTO link's forked host held to one
/// arena made 523,000 context switches against 690 and took 1.6 times as
/// long.
#[inline]
pub fn restore_native_arenas() {
    #[cfg(all(target_os = "linux", target_env = "gnu"))]
    {
        let cpus = std::thread::available_parallelism().map_or(1, std::num::NonZeroUsize::get);
        let arenas = i32::try_from(cpus.saturating_mul(8)).unwrap_or(i32::MAX);
        // SAFETY: mallopt only adjusts glibc's allocator parameters.
        unsafe {
            libc::mallopt(libc::M_ARENA_MAX, arenas);
        }
    }
}
