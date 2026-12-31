//! Variadic arguments retain their C representation across private
//! transparent layers. Exercise two signatures of the same entry point.
use core::num::NonZeroUsize;

#[repr(transparent)]
#[derive(Clone, Copy)]
struct Number(i32);
#[repr(transparent)]
#[derive(Clone, Copy)]
struct Descriptor(Number);
#[repr(transparent)]
#[derive(Clone, Copy)]
struct Timestamp(libc::timespec);

fn write_bytes(output: Descriptor, bytes: &[u8]) -> i64 {
    let length = NonZeroUsize::new(bytes.len()).unwrap();
    // SAFETY: the slice covers the full nonzero length.
    unsafe { libc::syscall(libc::SYS_write, output, bytes.as_ptr(), length) }
}

pub fn run() {
    let mut stamp = Timestamp(libc::timespec { tv_sec: -1, tv_nsec: -1 });
    // SAFETY: the existing raw pointer targets an initialized output
    // record. The closure owns an exclusive borrow for the call.
    let mut query =
        || unsafe { libc::syscall(libc::SYS_clock_gettime, libc::CLOCK_MONOTONIC, &mut stamp as *mut Timestamp) };
    assert_eq!(query(), 0);
    assert!(stamp.0.tv_sec >= 0);
    assert!(stamp.0.tv_nsec >= 0 && stamp.0.tv_nsec < 1_000_000_000);
    let record = b"raw\xff\0!\n";
    assert_eq!(write_bytes(Descriptor(Number(-1)), record), -1);
    assert_eq!(write_bytes(Descriptor(Number(1)), record), 7);
}
