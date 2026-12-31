//! x86-64 GNU/Linux, with a readable pipe on standard input.
use core::sync::atomic::{AtomicI32, Ordering};
static WORD: AtomicI32 = AtomicI32::new(0);

fn poll() {
    // Ignore a negative fd, observe a readable pipe, reject an invalid
    // positive fd and leave the unrequested trailer unchanged.
    let entry = |fd| libc::pollfd { fd, events: libc::POLLIN, revents: -1 };
    let mut set = [entry(-1), entry(0), entry(i32::MAX), entry(0)];
    assert_eq!(unsafe { libc::poll(set.as_mut_ptr(), 3, 0) }, 2);
    assert_eq!(set[0].revents, 0);
    assert_eq!(set[1].revents & libc::POLLIN, libc::POLLIN);
    assert_eq!(set[2].revents, 32); // POLLNVAL
    assert_eq!(set[3].revents, -1);
    for i in 0..4 {
        assert_eq!(set[i].events, libc::POLLIN);
        assert_eq!(set[i].fd, [-1, 0, i32::MAX, 0][i]);
    }
    assert_eq!(unsafe { libc::poll(core::ptr::null_mut(), 0, 0) }, 0);
}

fn wait(expected: i32, timeout: *const libc::timespec, error: i32) {
    let op = libc::FUTEX_WAIT | libc::FUTEX_PRIVATE_FLAG;
    let value = unsafe { libc::syscall_rattle_va_1(libc::SYS_futex, &WORD, op, expected, timeout) };
    let actual = unsafe { *libc::__errno_location() };
    assert_eq!(value, -1);
    assert_eq!(actual, error);
}

fn main() {
    poll();
    let deadline = libc::timespec { tv_sec: 0, tv_nsec: 0 };
    for value in [-1, i32::MIN, i32::MAX, 0, 12345] {
        WORD.store(value, Ordering::Release);
        wait(!value, core::ptr::null(), libc::EAGAIN);
        wait(value, &deadline, 110); // ETIMEDOUT
        let op = libc::FUTEX_WAKE | libc::FUTEX_PRIVATE_FLAG;
        assert_eq!(unsafe { libc::syscall(libc::SYS_futex, &WORD, op, libc::INT_MAX) }, 0);
        assert_eq!(WORD.load(Ordering::Acquire), value);
    }
    println!("2 polls, 10 waits, 5 wakes");
}
