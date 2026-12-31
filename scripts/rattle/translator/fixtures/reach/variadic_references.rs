//! Exercise real variadic calls with both shared and mutable borrows.
//! The parent gives this process an isolated 16-byte regular file.
fn lock(request: &libc::flock) -> i32 {
    // SAFETY: F_SETLK reads one initialized lock request.
    unsafe { libc::fcntl(0, libc::F_SETLK, request) }
}

fn query(response: &mut libc::flock) -> i32 {
    // SAFETY: F_GETLK can update this caller's exclusive lock buffer.
    unsafe { libc::fcntl(0, libc::F_GETLK, response) }
}

// Like a thread entering and then leaving a protected update. Only
// this disposable client changes its mask. No handler is installed.
type Mask = libc::c_ulong;
const BLOCKED: Mask = (1 << (libc::SIGUSR1 - 1)) | (1 << (libc::SIGUSR2 - 1));

fn current() -> Mask {
    let mut mask: Mask = 0;
    // SAFETY: no input requests a query. The output holds one kernel
    // signal set on Linux x86-64.
    let n = unsafe {
        libc::syscall(libc::SYS_rt_sigprocmask, libc::SIG_SETMASK, core::ptr::null::<Mask>(), &mut mask, 8usize)
    };
    assert_eq!(n, 0);
    mask
}
fn restore(previous: &Mask) {
    // SAFETY: this mask was just read from the same thread.
    let n = unsafe {
        libc::syscall(libc::SYS_rt_sigprocmask, libc::SIG_SETMASK, previous, core::ptr::null_mut::<Mask>(), 8usize)
    };
    assert_eq!(n, 0);
}
fn masks() {
    let initial = current();
    let mut previous: Mask = 0;
    // SAFETY: the kernel reads one initialized 64-bit mask and writes
    // another to an independent local. Neither pointer is retained.
    let n = unsafe { libc::syscall(libc::SYS_rt_sigprocmask, libc::SIG_BLOCK, &BLOCKED, &mut previous, 8usize) };
    assert_eq!(n, 0);
    let during = current();
    restore(&previous);
    assert_eq!(previous, initial);
    assert_eq!(during, initial | BLOCKED);
    assert_eq!(current(), initial);
}

pub fn run() {
    masks();
    let mut request =
        libc::flock { l_type: libc::F_RDLCK as i16, l_whence: libc::SEEK_SET as i16, l_start: 0, l_len: 16, l_pid: 0 };
    assert_eq!(lock(&request), 0);
    request.l_type = libc::F_WRLCK as i16;
    assert_eq!(query(&mut request), 0);
    // POSIX record locks owned by the caller do not conflict.
    assert_eq!(request.l_type, libc::F_UNLCK as i16);
    assert_eq!(lock(&request), 0);

    let mut subreaper = -1i32;
    let mut bytes = [0u8; 16];
    // SAFETY: the query writes a single int. The read and write each
    // cover the entire array, with no retained pointer or alias.
    unsafe {
        let result = libc::prctl(libc::PR_GET_CHILD_SUBREAPER, &mut subreaper, 0i32, 0i32, 0i32);
        assert_eq!(result, 0);
        assert!(subreaper == 0 || subreaper == 1);
        let read = libc::syscall(libc::SYS_read, 0i32, &mut bytes, 16usize);
        assert_eq!(read, 16);
        let written = libc::syscall(libc::SYS_write, 1i32, &bytes, 16usize);
        assert_eq!(written, 16);
    }
}
