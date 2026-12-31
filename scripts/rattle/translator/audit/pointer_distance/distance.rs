#[inline(never)]
pub unsafe fn distance(start: *const u8, end: *const u8) -> isize {
    unsafe { end.offset_from(start) }
}
