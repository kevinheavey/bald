//! Scalar MinGW-w64 CRT math cases.
#![no_std]
#![allow(dead_code, unused_imports, unused_macros)]

mod runtime;

use core::arch::asm;
use core::ffi::{CStr, c_char};
use core::hint::black_box;
use runtime::{Handle, check};

#[repr(C, align(16))]
#[derive(Clone, Copy)]
struct Wide([u8; 10]);

impl Wide {
    fn from_f64(input: f64) -> Self {
        let mut out = Self([0; 10]);
        unsafe {
            asm!("fld qword ptr [{src}]", "fstp tbyte ptr [{out}]",
                src = in(reg) &input, out = in(reg) &mut out, options(nostack, preserves_flags));
        }
        out
    }

    fn double(self) -> f64 {
        let mut out = 0.0;
        unsafe {
            asm!("fld tbyte ptr [{src}]", "fstp qword ptr [{out}]",
                src = in(reg) &self, out = in(reg) &mut out, options(nostack, preserves_flags));
        }
        out
    }
}

// The safe imports take only scalar arguments. Domain and range
// errors are reported by the CRT and require no caller memory guarantees.
unsafe extern "C" {
    #[cfg(any(exp_denormal, power))]
    safe fn exp(value: f64) -> f64;
    #[cfg(power)]
    safe fn log(value: f64) -> f64;
    fn expm1(value: f64) -> f64;
    fn expm1f(value: f32) -> f32;
    fn expm1l(value: Wide) -> Wide;
    #[cfg(remainder)]
    safe fn fmod(value: f64, divisor: f64) -> f64;
    #[cfg(any(powi, power))]
    safe fn pow(value: f64, exponent: f64) -> f64;
    fn powl(value: Wide, exponent: Wide) -> Wide;
    fn sqrt(value: f64) -> f64;
    #[cfg(finite)]
    safe fn _finite(value: f64) -> i32;
    fn _errno() -> *mut i32;
}

unsafe extern "system" {
    fn GetModuleHandleA(name: *const c_char) -> Handle;
}

fn equivalent(actual: f64, expected: f64) {
    check(actual == expected || actual.is_nan() && expected.is_nan());
}

#[cfg(exp_denormal)]
fn testcase(_: i32) {
    let denormal = exp(black_box(-709.0));
    check(denormal > 0.0 && denormal.is_subnormal());
}

#[cfg(exp_minus_one)]
fn testcase(_: i32) {
    for (input, expected) in
        [(0.0, 0.0), (f64::NAN, f64::NAN), (-0.0, -0.0), (f64::NEG_INFINITY, -1.0), (f64::INFINITY, f64::INFINITY)]
    {
        let input = black_box(input);
        unsafe {
            equivalent(expm1(input), expected);
            equivalent(f64::from(expm1f(input as f32)), expected);
            equivalent(expm1l(Wide::from_f64(input)).double(), expected);
        }
    }
}

#[cfg(remainder)]
fn testcase(_: i32) {
    for shift in 0..5 {
        for divisor in [0.05, 0.1, 0.5] {
            let actual = fmod(f64::from(1 << shift), black_box(divisor));
            check(actual >= 0.0 && actual < divisor);
        }
    }
}

#[cfg(powi)]
fn testcase(_: i32) {
    let multiplier = pow(10.0, black_box(15.0));
    let mut previous = 0.0;
    for exponent in -300..-290 {
        let result = pow(10.0, f64::from(exponent));
        let tiny = pow(10.0, f64::from(exponent - 15));
        check(result > previous && tiny > 0.0 && tiny.is_subnormal() == (exponent <= -293));
        check(((tiny * multiplier - result) / result).abs() < 1e-7);
        previous = result;
    }
}

#[cfg(power)]
extern "C" fn log_exp(base: f64, exponent: f64) -> f64 {
    exp(exponent * log(base))
}

#[cfg(power)]
fn sum_pow(function: unsafe extern "C" fn(f64, f64) -> f64) -> f64 {
    let (mut base, mut exponent, mut sum) = (1.0, 1.0, 0.0);
    for _ in 0..16384 {
        base += 0.01;
        exponent -= 0.01;
        sum += unsafe { function(base, exponent) };
    }
    sum
}

#[cfg(power)]
fn testcase(_: i32) {
    let dll = if cfg!(ucrt) { c"ucrtbase.dll" } else { c"msvcrt.dll" };
    let module = unsafe { GetModuleHandleA(dll.as_ptr()) };
    check(!module.is_null());
    let native: unsafe extern "C" fn(f64, f64) -> f64 =
        unsafe { core::mem::transmute(runtime::symbol(module, c"pow")) };
    let reference = sum_pow(log_exp);
    for function in [pow, native] {
        check((sum_pow(function) - reference).abs() < 1e-10);
        unsafe {
            equivalent(function(-1.0, 2.0), 1.0);
            equivalent(function(-1.0, 2.2), f64::NAN);
            equivalent(function(2.0, -1.0), 0.5);
        }
    }
}

#[cfg(speed)]
fn testcase(_: i32) {
    let mut sum = 0.0;
    let mut input = 1.0;
    let half = Wide::from_f64(0.5);
    // Use the upstream progressively increasing arguments without turning
    // the regular linker test run into a throughput benchmark.
    for _ in 0..32768 {
        sum += unsafe { powl(Wide::from_f64(input), half).double() };
        input += 0.03;
    }
    check(sum.is_finite() && sum > 32768.0);
}

#[cfg(finite)]
fn testcase(argc: i32) {
    check(_finite(f64::from(argc as f32)) != 0);
}

#[cfg(matherr)]
#[repr(C)]
struct Exception {
    kind: i32,
    name: *const c_char,
    arg1: f64,
    arg2: f64,
    result: f64,
}

#[cfg(matherr)]
#[unsafe(no_mangle)]
extern "C" fn _matherr(error: *mut Exception) -> i32 {
    let error = unsafe { &mut *error };
    check(error.kind == 1 && error.arg1 == -1.0 && error.result.is_nan());
    check(unsafe { CStr::from_ptr(error.name) } == c"sqrt");
    error.result = 42.0;
    1
}

#[cfg(matherr)]
fn testcase(_: i32) {
    unsafe {
        *_errno() = 0;
        let result = sqrt(black_box(-1.0));
        check(result == 42.0 && *_errno() == 0);
    }
}

#[cfg(float_suite)]
fn close(float: f32, double: f64, wide: Wide) {
    let wide = wide.double();
    if double.is_nan() {
        check(float.is_nan() && wide.is_nan());
    } else {
        check((f64::from(float) - double).abs() <= 1e-5 * (1.0 + double.abs()));
        check((wide - double).abs() <= 1e-12 * (1.0 + double.abs()));
    }
}

macro_rules! unary {
    ($float:literal, $double:literal, $wide:literal) => {{
        unsafe extern "C" {
            #[link_name = $float]
            fn single(x: f32) -> f32;
            #[link_name = $double]
            fn double(x: f64) -> f64;
            #[link_name = $wide]
            fn wide(x: Wide) -> Wide;
        }
        let x = black_box(3.51);
        unsafe { close(single(x as f32), double(x), wide(Wide::from_f64(x))) };
    }};
}

macro_rules! binary {
    ($float:literal, $double:literal, $wide:literal, $rhs:expr) => {{
        unsafe extern "C" {
            #[link_name = $float]
            fn single(x: f32, y: f32) -> f32;
            #[link_name = $double]
            fn double(x: f64, y: f64) -> f64;
            #[link_name = $wide]
            fn wide(x: Wide, y: Wide) -> Wide;
        }
        let (x, y) = (black_box(3.51f64), black_box($rhs));
        unsafe { close(single(x as f32, y as f32), double(x, y), wide(Wide::from_f64(x), Wide::from_f64(y))) };
    }};
}

macro_rules! integer_result {
    ($float:literal, $double:literal, $wide:literal, $ty:ty, $expected:expr) => {{
        unsafe extern "C" {
            #[link_name = $float]
            fn single(x: f32) -> $ty;
            #[link_name = $double]
            fn double(x: f64) -> $ty;
            #[link_name = $wide]
            fn wide(x: Wide) -> $ty;
        }
        let x = black_box(3.51);
        unsafe {
            check(single(x as f32) == $expected);
            check(double(x) == $expected);
            check(wide(Wide::from_f64(x)) == $expected);
        }
    }};
}

macro_rules! integer_argument {
    ($float:literal, $double:literal, $wide:literal) => {{
        unsafe extern "C" {
            #[link_name = $float]
            fn single(x: f32, exponent: i32) -> f32;
            #[link_name = $double]
            fn double(x: f64, exponent: i32) -> f64;
            #[link_name = $wide]
            fn wide(x: Wide, exponent: i32) -> Wide;
        }
        let x = black_box(3.51);
        unsafe { close(single(x as f32, 2), double(x, 2), wide(Wide::from_f64(x), 2)) };
    }};
}

#[cfg(float_suite)]
unsafe extern "C" {
    fn frexpf(x: f32, exponent: *mut i32) -> f32;
    fn frexp(x: f64, exponent: *mut i32) -> f64;
    fn frexpl(x: Wide, exponent: *mut i32) -> Wide;
    fn nexttowardf(x: f32, toward: Wide) -> f32;
    fn nexttoward(x: f64, toward: Wide) -> f64;
    fn nexttowardl(x: Wide, toward: Wide) -> Wide;
    fn fmaf(x: f32, y: f32, z: f32) -> f32;
    fn fma(x: f64, y: f64, z: f64) -> f64;
    fn fmal(x: Wide, y: Wide, z: Wide) -> Wide;
}

#[cfg(float_suite)]
fn testcase(_: i32) {
    check(core::mem::size_of::<f32>() == 4 && core::mem::size_of::<f64>() == 8 && core::mem::size_of::<Wide>() == 16);
    unary!("sinf", "sin", "sinl");
    unary!("cosf", "cos", "cosl");
    unary!("tanf", "tan", "tanl");
    unary!("sinhf", "sinh", "sinhl");
    unary!("coshf", "cosh", "coshl");
    unary!("tanhf", "tanh", "tanhl");
    unary!("asinf", "asin", "asinl");
    unary!("acosf", "acos", "acosl");
    unary!("atanf", "atan", "atanl");
    binary!("atan2f", "atan2", "atan2l", 0.5);
    unary!("expf", "exp", "expl");
    unary!("exp2f", "exp2", "exp2l");
    binary!("powf", "pow", "powl", 2.0);
    unary!("sqrtf", "sqrt", "sqrtl");
    unary!("ceilf", "ceil", "ceill");
    unary!("floorf", "floor", "floorl");
    unary!("fabsf", "fabs", "fabsl");
    binary!("fmodf", "fmod", "fmodl", 2.5);
    unary!("log1pf", "log1p", "log1pl");
    unary!("log2f", "log2", "log2l");
    unary!("logbf", "logb", "logbl");
    unary!("tgammaf", "tgamma", "tgammal");
    unary!("lgammaf", "lgamma", "lgammal");
    unary!("erff", "erf", "erfl");
    unary!("erfcf", "erfc", "erfcl");
    unary!("nearbyintf", "nearbyint", "nearbyintl");
    unary!("rintf", "rint", "rintl");
    unary!("logf", "log", "logl");
    unary!("log10f", "log10", "log10l");
    unary!("roundf", "round", "roundl");
    unary!("truncf", "trunc", "truncl");
    binary!("remainderf", "remainder", "remainderl", 2.0);
    binary!("copysignf", "copysign", "copysignl", -1.0);
    binary!("fdimf", "fdim", "fdiml", 0.5);
    binary!("fmaxf", "fmax", "fmaxl", 0.5);
    binary!("fminf", "fmin", "fminl", 0.5);
    binary!("hypotf", "hypot", "hypotl", 1.5);
    unary!("cbrtf", "cbrt", "cbrtl");
    integer_result!("lrintf", "lrint", "lrintl", i32, 4);
    integer_result!("llrintf", "llrint", "llrintl", i64, 4);
    integer_result!("lroundf", "lround", "lroundl", i32, 4);
    integer_result!("llroundf", "llround", "llroundl", i64, 4);
    integer_result!("ilogbf", "ilogb", "ilogbl", i32, 1);
    integer_argument!("ldexpf", "ldexp", "ldexpl");
    integer_argument!("scalbnf", "scalbn", "scalbnl");
    integer_argument!("scalblnf", "scalbln", "scalblnl");
    let x = black_box(3.51);
    let wide = Wide::from_f64(x);
    let half = Wide::from_f64(0.5);
    let mut exponents = [0; 3];
    unsafe {
        close(frexpf(x as f32, &mut exponents[0]), frexp(x, &mut exponents[1]), frexpl(wide, &mut exponents[2]));
        check(exponents == [2; 3]);
        check(nexttowardf(x as f32, half) < x as f32);
        check(nexttoward(x, half) < x);
        check(nexttowardl(wide, half).0 != wide.0);
        close(fmaf(x as f32, 2.0, 1.5), fma(x, 2.0, 1.5), fmal(wide, Wide::from_f64(2.0), Wide::from_f64(1.5)));
    }
    let infinity = Wide::from_f64(f64::NEG_INFINITY).double();
    check(infinity.is_infinite() && !infinity.is_nan());
}

#[unsafe(no_mangle)]
extern "C" fn main(argc: i32) -> i32 {
    testcase(argc);
    0
}
