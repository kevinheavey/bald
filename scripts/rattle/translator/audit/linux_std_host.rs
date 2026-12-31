// Linux x86-64. Command 1 is F_GETFD. Descriptor 1 is the captured
// output pipe. The kernel cannot allocate i32::MAX as a descriptor.
use std::ffi::{c_int, c_void};
use std::io::Error;

unsafe extern "C" {
    fn fcntl(fd: c_int, cmd: c_int, ...) -> c_int;
    fn read(fd: c_int, data: *mut c_void, len: usize) -> isize;
}

fn main() {
    // SAFETY: F_GETFD takes no third argument and does not transfer ownership.
    let good = unsafe { fcntl(1, 1) };
    // SAFETY: The same operation may reject the invalid descriptor.
    let bad = unsafe { fcntl(i32::MAX, 1) };
    let fd_error = Error::last_os_error().raw_os_error().unwrap();
    let mut b = [0u8; 1];
    // SAFETY: The byte remains live and exclusively borrowed for the call.
    let bad_read = unsafe { read(i32::MAX, b.as_mut_ptr().cast(), b.len()) };
    let read_error = Error::last_os_error().raw_os_error().unwrap();
    assert!(good >= 0);
    assert_eq!((bad, fd_error), (-1, 9));
    assert_eq!((bad_read, read_error), (-1, 9));
    assert_eq!(b[0], 0);
    println!("fcntl {good} {bad} errno {fd_error} read {bad_read} errno {read_error}");
}
