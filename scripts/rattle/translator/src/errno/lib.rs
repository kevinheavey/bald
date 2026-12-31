// GNU/Linux. libc maintains one errno location per calling thread.
// Read it before formatting, allocation, or another libc call.
pub struct Error;

unsafe extern "C" {
    fn __errno_location() -> *mut i32;
}

impl Error {
    #[inline]
    pub fn last_os_error() -> ::std::io::Error {
        // SAFETY: the GNU runtime returns the current thread's live
        // errno slot. Never retain its address across calls or threads.
        let code = unsafe { *__errno_location() };
        ::std::io::Error::from_raw_os_error(code)
    }
}
