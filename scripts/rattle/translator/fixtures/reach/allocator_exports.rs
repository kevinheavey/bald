fn main() {
    // SAFETY: the version query has no preconditions. Free the single
    // checked allocation through its matching allocator.
    unsafe {
        let version = mold_mimalloc_sys::mi_version();
        assert_eq!(version, 20302);
        let p = mold_mimalloc_sys::mi_malloc_aligned(121, 4096);
        assert!(!p.is_null());
        assert_eq!(p as usize % 4096, 0);
        mold_mimalloc_sys::mi_free(p);
        println!("host {}", version);
    }
}
