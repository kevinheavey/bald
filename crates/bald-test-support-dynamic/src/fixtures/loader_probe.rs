use std::ffi::{CStr, CString, c_char, c_int, c_void};
use std::os::unix::ffi::OsStrExt;

const RTLD_NOW: c_int = 2;

#[link(name = "dl")]
unsafe extern "C" {
    fn dlopen(filename: *const c_char, flags: c_int) -> *mut c_void;
    fn dlsym(handle: *mut c_void, name: *const c_char) -> *mut c_void;
    fn dlerror() -> *const c_char;
}

fn main() {
    let args: Vec<_> = std::env::args_os().skip(1).collect();
    let [library, symbol, kind, expected] = args.as_slice() else {
        panic!("expected a library path, symbol, lookup kind, and expected value");
    };
    let library = CString::new(library.as_bytes()).unwrap();
    let symbol = CString::new(symbol.as_bytes()).unwrap();
    // SAFETY: both strings are terminated and retained for the loader calls.
    let handle = unsafe { dlopen(library.as_ptr(), RTLD_NOW) };
    if handle.is_null() {
        // SAFETY: dlopen just failed on this thread.
        let message = unsafe { dlerror() };
        // SAFETY: a non-null message points to a live NUL-terminated diagnostic.
        let error = (!message.is_null()).then(|| unsafe { CStr::from_ptr(message) });
        panic!("dlopen {library:?}: {error:?}");
    }
    // SAFETY: the handle was just opened and stays live until this process exits.
    let address = unsafe { dlsym(handle, symbol.as_ptr()) };
    let expected = expected.to_str().unwrap();
    match kind.to_str() {
        Some("absolute") => assert_eq!(address.addr(), expected.parse::<usize>().unwrap(), "{symbol:?}"),
        Some("int-function") => {
            assert!(!address.is_null(), "{symbol:?} was not found");
            // SAFETY: the caller's fixture defines this symbol as a C int(void) function.
            let value = unsafe { std::mem::transmute::<_, unsafe extern "C" fn() -> c_int>(address)() };
            assert_eq!(value, expected.parse::<c_int>().unwrap(), "{symbol:?}");
        }
        _ => panic!("unknown loader lookup kind {kind:?}"),
    }
}
