//! The C library owns both streams. Observe the descriptor sizes while
//! the data is still buffered, then after flushing one stream and all.
use libc::FILE;

/// The stream must be live and associated with a descriptor.
unsafe fn size(stream: *mut FILE) -> i64 {
    let mut record = std::mem::MaybeUninit::<libc::stat>::uninit();
    // SAFETY: the caller keeps the stream open. fstat writes a complete
    // stat on success and never uses the descriptor's current position.
    unsafe {
        let fd = libc::fileno(stream);
        assert!(fd >= 0);
        assert_eq!(libc::fstat(fd, record.as_mut_ptr()), 0);
        record.assume_init().st_size
    }
}

pub fn run() {
    let mut first = [0i8; 4096];
    let mut second = [0i8; 4096];
    // SAFETY: the private streams have no prior I/O. The disjoint buffers
    // stay live and exclusively available to C until both streams close.
    unsafe {
        let a = libc::tmpfile();
        let b = libc::tmpfile();
        assert!(!a.is_null() && !b.is_null() && a != b);
        assert_eq!(libc::setvbuf(a, first.as_mut_ptr(), libc::_IOFBF, 4096), 0);
        assert_eq!(libc::setvbuf(b, second.as_mut_ptr(), libc::_IOFBF, 4096), 0);
        assert_eq!(libc::fputc(255, a), 255);
        assert_eq!(libc::fputc(0, b), 0);
        assert_eq!(size(a), 0);
        assert_eq!(size(b), 0);
        assert_eq!(libc::fflush(a), 0);
        assert_eq!(size(a), 1);
        assert_eq!(size(b), 0);
        assert_eq!(libc::fputc(37, a), 37);
        assert_eq!(libc::fputc(81, b), 81);
        assert_eq!(libc::fflush(std::ptr::null_mut()), 0);
        assert_eq!(size(a), 2);
        assert_eq!(size(b), 2);
        libc::rewind(a);
        libc::rewind(b);
        assert_eq!(libc::fgetc(a), 255);
        assert_eq!(libc::fgetc(a), 37);
        assert_eq!(libc::fgetc(b), 0);
        assert_eq!(libc::fgetc(b), 81);
        assert_eq!(libc::fclose(a), 0);
        assert_eq!(libc::fclose(b), 0);
    }
}
