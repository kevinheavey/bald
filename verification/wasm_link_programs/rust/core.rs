//! Rust without `std`, for the smallest instruction set.
#![no_std]

#[panic_handler]
fn panic(_: &core::panic::PanicInfo) -> ! {
    core::arch::wasm32::unreachable()
}

static TABLE: [fn(u64) -> u64; 3] = [|x| x.pow(3), |x| (x as f64).sqrt() as u64, |x| x.rotate_left(60)];

trait Root {
    fn sqrt(self) -> f64;
}
impl Root for f64 {
    fn sqrt(self) -> f64 {
        (1..40).fold(self, |x, _| (x + self / x) / 2.0)
    }
}

#[unsafe(no_mangle)]
pub extern "C" fn apply(which: usize, x: u64) -> u64 {
    TABLE[which](x)
}

/// 128-bit division comes from `compiler_builtins`.
#[unsafe(no_mangle)]
pub extern "C" fn scale(x: u64, by: u64, over: u64) -> u64 {
    (u128::from(x) * u128::from(by) / u128::from(over)) as u64
}
