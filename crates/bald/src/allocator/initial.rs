use bald_memory_advice::huge::Pages;

fn area() -> Option<Pages<'static>> {
    unsafe extern "C" {
        fn mi_arena_area(id: std::ffi::c_int, bytes: *mut usize) -> *mut std::ffi::c_void;
    }
    let mut bytes = 0;
    // SAFETY: mimalloc 2.3.2 arena IDs start at one. The output is writable.
    // This process owns the allocator, which retains its first OS reservation
    // for the process lifetime. We borrow only its backing-page policy.
    unsafe {
        let address = mi_arena_area(1, &mut bytes);
        if address.is_null() || bytes == 0 {
            return None;
        }
        Some(Pages::from_raw(address, bytes))
    }
}

fn restore() {
    if let Some(area) = area() {
        area.prefer_huge();
    }
}

pub(super) fn defer() {
    // Mimalloc accepts case-insensitive environment names. Explicit settings
    // retain control of their original backing policy, including legacy names.
    if ["ARENA_EAGER_COMMIT", "EAGER_REGION_COMMIT", "ALLOW_THP", "RESERVE_HUGE_OS_PAGES", "RESERVE_OS_MEMORY"]
        .into_iter()
        .any(bald_env::mimalloc_set)
    {
        return;
    }
    // Main-thread startup has already touched this huge page. Preserve it,
    // and avoid partially populated huge pages in later workers' blocks.
    if let Some(tail) = area().and_then(Pages::after_first_huge_page)
        && tail.prefer_small()
    {
        bald_memory_advice::process_heap::install(restore);
    }
}
