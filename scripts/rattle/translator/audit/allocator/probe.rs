// Same test ABI as the Rattle image. GlobalAlloc itself only accepts
// nonzero valid layouts. Probe its C boundary for the other cases.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn bald_test_memory(
    op: u8,
    data: *mut u8,
    size: usize,
    align: usize,
    new_size: usize,
) -> *mut u8 {
    unsafe {
        match op {
            0 => bald_allocate(size, align),
            1 => bald_zeroed(size, align),
            2 => bald_resize(data, size, new_size, align),
            3 => {
                bald_free(data, size, align);
                std::ptr::null_mut()
            }
            _ => std::process::abort(),
        }
    }
}
