//! The C library's `pow` and `log2`, for the rare layout orders that need
//! them, without making every dynamically linked glibc start load libm.so.6.
//!
//! A start that loads libm pays ~80 us of CPU before `main` (open, map,
//! relocate, bind). Only call-graph and balanced-partition sorting use these
//! functions, so the library is opened on first use instead. Results are
//! glibc's own, bit for bit, so layouts do not change.

#[cfg(all(target_os = "linux", target_env = "gnu", not(target_feature = "crt-static")))]
mod lazy {
    use bald_dynamic_library::{library::DynamicLibrary, optional_symbol};
    use bald_par::Once;

    pub(crate) struct Api {
        pub(crate) pow: extern "C" fn(f64, f64) -> f64,
        pub(crate) log2: extern "C" fn(f64) -> f64,
    }

    fn load() -> Api {
        type Pow = extern "C" fn(f64, f64) -> f64;
        type Log2 = extern "C" fn(f64) -> f64;
        // glibc's math library runs no code of ours, and is never closed.
        let library = DynamicLibrary::system(c"libm.so.6").expect("cannot load libm.so.6");
        Api {
            pow: optional_symbol!(library, c"pow", Pow).expect("libm.so.6 has no pow"),
            log2: optional_symbol!(library, c"log2", Log2).expect("libm.so.6 has no log2"),
        }
    }

    pub(crate) fn get() -> &'static Api {
        static API: Once<Api> = Once::new();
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
