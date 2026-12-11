//! The C library's `pow` and `log2`, for the rare layout orders that need
//! them, without making every dynamically linked glibc start load libm.so.6.
//!
//! A start that loads libm pays ~80 us of CPU before `main` (open, map,
//! relocate, bind). Only call-graph and balanced-partition sorting use these
//! functions, so the library is opened on first use instead. Results are
//! glibc's own, bit for bit, so layouts do not change.

#[cfg(all(target_os = "linux", target_env = "gnu", not(target_feature = "crt-static")))]
mod lazy {
    use std::ffi::{CStr, c_void};
    use std::sync::OnceLock;

    pub(crate) struct Api {
        pub(crate) pow: extern "C" fn(f64, f64) -> f64,
        pub(crate) log2: extern "C" fn(f64) -> f64,
    }

    fn symbol(library: *mut c_void, name: &CStr) -> *mut c_void {
        // SAFETY: library is a live dlopen handle and name is terminated.
        let address = unsafe { libc::dlsym(library, name.as_ptr()) };
        assert!(!address.is_null(), "libm.so.6 has no {}", name.to_string_lossy());
        address
    }

    fn load() -> Api {
        // SAFETY: opening glibc's math library runs no code of ours; the
        // handle is never closed, so the functions live for the process.
        let library = unsafe { libc::dlopen(c"libm.so.6".as_ptr(), libc::RTLD_NOW | libc::RTLD_LOCAL) };
        assert!(!library.is_null(), "cannot load libm.so.6");
        // SAFETY: C99 specifies these names and signatures, and POSIX permits
        // converting dlsym's result to a function pointer.
        unsafe {
            Api {
                pow: std::mem::transmute::<*mut c_void, extern "C" fn(f64, f64) -> f64>(symbol(library, c"pow")),
                log2: std::mem::transmute::<*mut c_void, extern "C" fn(f64) -> f64>(symbol(library, c"log2")),
            }
        }
    }

    pub(crate) fn get() -> &'static Api {
        static API: OnceLock<Api> = OnceLock::new();
        API.get_or_init(load)
    }
}

/// `x` raised to `y`, as C's `pow` computes it.
#[inline]
pub fn pow(x: f64, y: f64) -> f64 {
    #[cfg(all(target_os = "linux", target_env = "gnu", not(target_feature = "crt-static")))]
    return (lazy::get().pow)(x, y);
    #[cfg(not(all(target_os = "linux", target_env = "gnu", not(target_feature = "crt-static"))))]
    return x.powf(y);
}

/// The base-2 logarithm of `x`, as C's `log2` computes it.
#[inline]
pub fn log2(x: f64) -> f64 {
    #[cfg(all(target_os = "linux", target_env = "gnu", not(target_feature = "crt-static")))]
    return (lazy::get().log2)(x);
    #[cfg(not(all(target_os = "linux", target_env = "gnu", not(target_feature = "crt-static"))))]
    return x.log2();
}

#[cfg(test)]
mod tests {
    #[test]
    fn matches_the_standard_library() {
        for x in [0.0, 1e-300, 0.1, 0.5, 1.0, 2.0, 3.0, 10.0, 12345.678, 1e300, f64::INFINITY] {
            assert_eq!(super::log2(x).to_bits(), x.log2().to_bits(), "log2({x})");
            for y in [-0.25, 0.25, 16.0, -3.0, 0.0] {
                assert_eq!(super::pow(x, y).to_bits(), x.powf(y).to_bits(), "pow({x}, {y})");
            }
        }
        assert!(super::log2(-1.0).is_nan());
    }
}
