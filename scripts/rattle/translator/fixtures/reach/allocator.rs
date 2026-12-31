use core::ffi::c_void;
use mold_mimalloc_sys as alloc;
unsafe extern "C" {
    fn malloc(n: usize) -> *mut c_void;
    fn free(p: *mut c_void);
}
fn main() {
    unsafe {
        let v = alloc::mi_option_get(23);
        let other = if v == 128 { 256 } else { 128 };
        alloc::mi_option_set(23, other);
        assert_eq!(alloc::mi_option_get(23), other);
        alloc::mi_option_set(23, v);
        assert_eq!(alloc::mi_option_get(23), v);
        let enabled = alloc::mi_option_get(4);
        alloc::mi_option_set_default(4, enabled);
        let p = malloc(73);
        assert!(!p.is_null());
        assert!(alloc::mi_is_in_heap_region(p));
        assert!(alloc::mi_usable_size(p) >= 73);
        alloc::mi_free(p);
        let q = alloc::mi_malloc(257);
        assert!(!q.is_null());
        assert!(alloc::mi_usable_size(q) >= 257);
        free(q);
        let heap = alloc::mi_heap_new();
        assert!(!heap.is_null());
        let t = alloc::mi_heap_malloc(heap, 93);
        assert!(!t.is_null());
        assert!(alloc::mi_heap_contains_block(heap, t));
        alloc::mi_free(t);
        alloc::mi_heap_delete(heap);
    }
    println!("allocator override ok");
}
