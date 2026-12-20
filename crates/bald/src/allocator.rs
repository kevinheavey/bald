//! Process-owned mimalloc policy; embedded libraries do not change it.

use nix::sys::prctl::{get_thp_disable, set_thp_disable};

#[cfg(target_arch = "x86_64")]
mod initial;

/// Whether the startup constructor turned transparent huge pages off.
static STARTUP_THP_OFF: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);

/// Runs before Rust's runtime makes its first allocation. That allocation
/// would otherwise fault mimalloc's first arena block in as one huge page,
/// which the fork-mode link child then copies 4 KiB at a time as it writes
/// to it. `configure` restores huge pages for everything allocated later.
extern "C" fn small_startup_pages() {
    // malloc is also used before Rust starts. Its first mimalloc arena must
    // leave room for the bump region, inputs and worker stacks under RLIMIT_AS.
    // Option 23 is arena_reserve (KiB) in the pinned mimalloc 2.3.2 header.
    // Preserve smaller user settings and leave unlimited processes unchanged.
    use nix::sys::resource::{RLIM_INFINITY, Resource, getrlimit};
    if let Ok((limit, _)) = getrlimit(Resource::RLIMIT_AS)
        && limit != RLIM_INFINITY
    {
        // SAFETY: these mimalloc option operations allocate nothing. No worker
        // exists and Rust startup has not reserved an arena yet.
        unsafe {
            let arena = mold_mimalloc_sys::mi_option_get(23);
            let budget = libc::c_long::try_from(limit / (4 * 1024)).unwrap_or(libc::c_long::MAX);
            if arena > budget {
                mold_mimalloc_sys::mi_option_set(23, budget);
            }
        }
    }
    if get_thp_disable() == Ok(false) && !bald_env::mimalloc_set("ALLOW_THP") && set_thp_disable(true).is_ok() {
        STARTUP_THP_OFF.store(true, std::sync::atomic::Ordering::Relaxed);
    }
}
#[used]
#[unsafe(link_section = ".init_array")]
static SMALL_STARTUP_PAGES: extern "C" fn() = small_startup_pages;

pub fn configure() {
    // On x86-64 the link keeps transparent huge pages off. Zeroing whole
    // 2 MiB pages for partly used per-thread chunks, mimalloc segments and
    // buffers cost more DRAM traffic than the TLB saved: a ruff link wrote
    // 0.61 GB to DRAM with them and 0.43 GB without, and the scorecard was
    // level or faster on 16 of 18 rows (w6-nogc 1.05x, w7-fsections 1.03x;
    // the worst 0.993x), the captured ruff, typst and CMake links 2-6 ms
    // faster over an existing output (Ryzen 7950X3D, 2026-12-15). An
    // ELF link lifts this while it reads and resolves its inputs, for
    // mimalloc's segments (`bald_memory_advice::metadata_pages`), and
    // while writing an ext4 output that can use large folios. An explicit
    // MIMALLOC_ALLOW_THP leaves the process restriction unset by Bald.
    if cfg!(target_arch = "x86_64") && !bald_env::mimalloc_set("ALLOW_THP") {
        let _ = set_thp_disable(true);
        bald_memory_advice::keep_thp_off();
    } else if STARTUP_THP_OFF.load(std::sync::atomic::Ordering::Relaxed) {
        let _ = set_thp_disable(false);
    }
    // Option 4 is arena_eager_commit in the pinned mimalloc 2.3.2 header.
    // Future arenas commit on demand; Rust startup already committed the first.
    // set_default preserves explicit MIMALLOC_* environment overrides.
    // SAFETY: this is a valid option ID; no link workers exist yet.
    unsafe { mold_mimalloc_sys::mi_option_set_default(4, 0) };
    #[cfg(target_arch = "x86_64")]
    bald_memory_advice::process_heap::install_deferrer(initial::defer);
}
