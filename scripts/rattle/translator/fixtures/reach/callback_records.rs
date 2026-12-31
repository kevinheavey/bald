//! Exercise required, optional and stored callbacks with the host C
//! runtime. All data and function pointers live through their calls.
use core::ffi::c_void;
use core::sync::atomic::{AtomicUsize, Ordering};

static CALLS: AtomicUsize = AtomicUsize::new(0);
static mut ONCE: libc::pthread_once_t = libc::PTHREAD_ONCE_INIT;

extern "C" fn initialize() {
    CALLS.fetch_add(1, Ordering::SeqCst);
}

unsafe extern "C" fn compare(a: *const c_void, b: *const c_void) -> i32 {
    // SAFETY: qsort_r and bsearch pass aligned elements or keys of
    // the same registered width. No subtraction can overflow.
    let left = unsafe { *a.cast::<i32>() };
    let right = unsafe { *b.cast::<i32>() };
    if left < right {
        -1
    } else if left > right {
        1
    } else {
        0
    }
}

unsafe extern "C" fn compare_counted(a: *const c_void, b: *const c_void, context: *mut c_void) -> i32 {
    // SAFETY: the calling thread owns this counter until qsort_r returns.
    unsafe {
        *context.cast::<usize>() += 1;
        compare(a, b)
    }
}

// Return a nonzero value for an invalid input without unwinding into C.
// When context is non-null the caller asks for a single object only.
unsafe extern "C" fn inspect_object(info: *mut libc::dl_phdr_info, size: usize, context: *mut c_void) -> i32 {
    if info.is_null() || size < core::mem::size_of::<libc::dl_phdr_info>() {
        return -1;
    }
    // SAFETY: glibc keeps the record and its program headers live during
    // this synchronous callback. No views survive the call.
    let info = unsafe { &*info };
    if info.dlpi_phdr.is_null() || info.dlpi_phnum == 0 {
        return -2;
    }
    let headers = unsafe { core::slice::from_raw_parts(info.dlpi_phdr, usize::from(info.dlpi_phnum)) };
    let mut load = false;
    for ph in headers {
        if ph.p_type == libc::PT_LOAD {
            if ph.p_memsz < ph.p_filesz {
                return -3;
            }
            load = true;
        }
    }
    if !load {
        return -4;
    }
    if context.is_null() {
        return 0;
    }
    // SAFETY: the non-null context points to the caller's exclusive u32.
    unsafe { *context.cast::<u32>() += 1 };
    37
}

fn inspect_headers() {
    assert_eq!(core::mem::size_of::<libc::dl_phdr_info>(), 64);
    assert_eq!(core::mem::offset_of!(libc::dl_phdr_info, dlpi_phdr), 16);
    assert_eq!(core::mem::offset_of!(libc::dl_phdr_info, dlpi_phnum), 24);
    assert_eq!(core::mem::size_of::<libc::Elf64_Phdr>(), 56);
    let mut count = 0u32;
    // SAFETY: both contexts are valid for the duration of this call.
    // The loader must stop on the first nonzero callback result.
    unsafe {
        let first = libc::dl_iterate_phdr(Some(inspect_object), (&raw mut count).cast());
        assert_eq!(first, 37);
        assert_eq!(count, 1);
        let all = libc::dl_iterate_phdr(Some(inspect_object), core::ptr::null_mut());
        assert_eq!(all, 0);
    }
}

pub fn run() {
    inspect_headers();
    let mut data = [9i32, i32::MIN, -1, i32::MAX, 0, -1, 7];
    let mut counter = 0usize;
    let size = core::mem::size_of::<i32>();
    // SAFETY: the static once control and non-unwinding callback are
    // shared for the life of this program. The signal call only queries
    // the current action. The buffer is never read as an initialized value.
    unsafe {
        for _ in 0..2 {
            let result = libc::pthread_once(&raw mut ONCE, initialize);
            assert_eq!(result, 0);
        }
        assert_eq!(CALLS.load(Ordering::SeqCst), 1);
        let mut action = core::mem::MaybeUninit::<libc::sigaction>::uninit();
        let result = libc::sigaction(libc::SIGUSR1, core::ptr::null(), action.as_mut_ptr());
        assert_eq!(result, 0);
    }
    assert_eq!(core::mem::size_of::<libc::sigaction>(), 152);
    assert_eq!(core::mem::offset_of!(libc::sigaction, sa_restorer), 144);
    // SAFETY: the C library can permute all seven initialized integers.
    // The comparator and counter have the C declaration's exact types.
    unsafe {
        libc::qsort_r(data.as_mut_ptr().cast(), data.len(), size, Some(compare_counted), (&raw mut counter).cast());
    }
    assert!(counter > 0);
    let expected = [i32::MIN, -1, -1, 0, 7, 9, i32::MAX];
    assert_eq!(data, expected);
    for key in [i32::MIN, -1, 0, 2, 7, 9, i32::MAX] {
        // SAFETY: ordered input, valid key and the same comparator.
        // A non-null result points at an element of data.
        let found =
            unsafe { libc::bsearch((&raw const key).cast(), data.as_ptr().cast(), data.len(), size, Some(compare)) };
        if key == 2 {
            assert!(found.is_null());
        } else {
            assert!(!found.is_null());
            assert_eq!(unsafe { *found.cast::<i32>() }, key);
        }
    }
}
