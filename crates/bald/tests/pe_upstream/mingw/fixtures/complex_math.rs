//! The MinGW-w64 complex CRT tests, using the GNU Windows C ABI.
#![no_std]
#![allow(dead_code, unused_imports, unused_macros)]

mod runtime;

#[cfg(not(cpow))]
mod complex_cases;

use core::arch::asm;
use core::ffi::c_char;

#[derive(Clone, Copy)]
#[repr(C)]
struct Complex<T>(T, T);

// The meaningful bits of GNU long double are the same in PE32 and PE32+.
// The padding aligns each member to the corresponding C ABI.
#[derive(Clone, Copy)]
#[cfg_attr(target_arch = "x86", repr(C, align(4)))]
#[cfg_attr(target_arch = "x86_64", repr(C, align(16)))]
struct Wide([u8; 10]);

impl Wide {
    const fn new(mantissa: u64, exponent: u16) -> Self {
        let [a, b, c, d, e, f, g, h] = mantissa.to_le_bytes();
        let [i, j] = exponent.to_le_bytes();
        Self([a, b, c, d, e, f, g, h, i, j])
    }

    const fn neg(mut self) -> Self {
        self.0[9] ^= 0x80;
        self
    }

    fn magnitude(self) -> (u16, u64) {
        let [a, b, c, d, e, f, g, h, i, j] = self.0;
        (u16::from_le_bytes([i, j]) & 0x7fff, u64::from_le_bytes([a, b, c, d, e, f, g, h]))
    }

    fn compare(self, actual: Self, ignore_sign: bool) -> bool {
        let expected_mag = self.magnitude();
        let actual_mag = actual.magnitude();
        let infinity = (0x7fff, 0x8000_0000_0000_0000);
        let signs_match = ignore_sign || (self.0[9] ^ actual.0[9]) & 0x80 == 0;
        match (expected_mag.cmp(&infinity), actual_mag.cmp(&infinity)) {
            (core::cmp::Ordering::Greater, core::cmp::Ordering::Greater) => true,
            (core::cmp::Ordering::Equal, core::cmp::Ordering::Equal) => signs_match,
            (core::cmp::Ordering::Less, core::cmp::Ordering::Less) => {
                if expected_mag == (0, 0) && actual_mag == (0, 0) {
                    return signs_match;
                }
                let mut diff = Self::new(0, 0);
                unsafe {
                    // Keep the subtraction in x87 precision. Casting down to
                    // f64 here would hide differences the upstream test detects.
                    asm!(
                        "fld tbyte ptr [{expected}]",
                        "fld tbyte ptr [{actual}]",
                        "fsubp st(1), st(0)",
                        "fabs",
                        "fstp tbyte ptr [{diff}]",
                        expected = in(reg) self.0.as_ptr(),
                        actual = in(reg) actual.0.as_ptr(),
                        diff = in(reg) diff.0.as_mut_ptr(),
                        options(nostack, preserves_flags),
                    );
                }
                diff.magnitude() <= (0x3fc1, 0x8000_0000_0000_0000) // 2 * LDBL_EPSILON
            }
            _ => false,
        }
    }
}

#[derive(Clone, Copy)]
struct Value {
    single: f32,
    double: f64,
    wide: Wide,
}

impl Value {
    const fn new(double: f64, mantissa: u64, exponent: u16) -> Self {
        Self { single: double as f32, double, wide: Wide::new(mantissa, exponent) }
    }

    const fn neg(self) -> Self {
        Self { single: -self.single, double: -self.double, wide: self.wide.neg() }
    }
}

struct Row([Value; 2], [Value; 2], [bool; 2]);

#[derive(Clone, Copy)]
enum Symmetry {
    None,
    Conjugate,
    Odd,
    Even,
}

macro_rules! compare_float {
    ($name:ident, $ty:ty) => {
        fn $name(expected: $ty, actual: $ty, ignore_sign: bool) -> bool {
            if expected.is_nan() || actual.is_nan() {
                return expected.is_nan() && actual.is_nan();
            }
            if expected == 0.0 && actual == 0.0 || expected.is_infinite() && actual.is_infinite() {
                return ignore_sign || expected.is_sign_negative() == actual.is_sign_negative();
            }
            (expected - actual).abs() <= 2.0 * <$ty>::EPSILON
        }
    };
}

compare_float!(compare_f32, f32);
compare_float!(compare_f64, f64);

unsafe extern "C" {
    #[link_name = "__mingw_printf"]
    fn printf(format: *const c_char, ...) -> i32;
}

macro_rules! complex_function {
    ($single:literal, $double:literal, $wide:literal, $symmetry:ident) => {
        unsafe extern "C" {
            #[link_name = $single]
            fn single(input: Complex<f32>) -> Complex<f32>;
            #[link_name = $double]
            fn double(input: Complex<f64>) -> Complex<f64>;
            #[link_name = $wide]
            fn wide(input: Complex<Wide>) -> Complex<Wide>;
        }

        fn matches([x, y]: [Value; 2], [re, im]: [Value; 2], [ignore_re, ignore_im]: [bool; 2]) -> bool {
            let s = unsafe { single(Complex(x.single, y.single)) };
            let d = unsafe { double(Complex(x.double, y.double)) };
            let w = unsafe { wide(Complex(x.wide, y.wide)) };
            compare_f32(re.single, s.0, ignore_re)
                && compare_f32(im.single, s.1, ignore_im)
                && compare_f64(re.double, d.0, ignore_re)
                && compare_f64(im.double, d.1, ignore_im)
                && re.wide.compare(w.0, ignore_re)
                && im.wide.compare(w.1, ignore_im)
        }

        const SYMMETRY: Symmetry = Symmetry::$symmetry;
    };
}

macro_rules! real_function {
    ($single:literal, $double:literal, $wide:literal, $symmetry:ident) => {
        unsafe extern "C" {
            #[link_name = $single]
            fn single(input: Complex<f32>) -> f32;
            #[link_name = $double]
            fn double(input: Complex<f64>) -> f64;
            #[cfg(target_arch = "x86_64")]
            #[link_name = $wide]
            fn wide(input: Complex<Wide>) -> Wide;
            #[cfg(target_arch = "x86")]
            #[link_name = $wide]
            fn wide_symbol();
            #[cfg(target_arch = "x86")]
            fn store_wide_result(input: &Complex<Wide>, output: &mut Wide);
        }

        // PE32 returns a scalar long double in ST(0). Move it into the Rust
        // output buffer, leaving the x87 stack empty for the next test call.
        #[cfg(target_arch = "x86")]
        core::arch::global_asm!(
            ".globl _store_wide_result",
            "_store_wide_result:",
            "push ebp",
            "mov ebp, esp",
            "and esp, -16",
            "sub esp, 8",
            "mov ecx, [ebp + 8]",
            "push dword ptr [ecx + 20]",
            "push dword ptr [ecx + 16]",
            "push dword ptr [ecx + 12]",
            "push dword ptr [ecx + 8]",
            "push dword ptr [ecx + 4]",
            "push dword ptr [ecx]",
            "call {function}",
            "mov eax, [ebp + 12]",
            "fstp tbyte ptr [eax]",
            "mov esp, ebp",
            "pop ebp",
            "ret",
            function = sym wide_symbol,
        );

        fn matches([x, y]: [Value; 2], [re, _]: [Value; 2], [ignore_re, _]: [bool; 2]) -> bool {
            let s = unsafe { single(Complex(x.single, y.single)) };
            let d = unsafe { double(Complex(x.double, y.double)) };
            #[cfg(target_arch = "x86_64")]
            let w = unsafe { wide(Complex(x.wide, y.wide)) };
            #[cfg(target_arch = "x86")]
            let w = {
                let mut result = Wide::new(0, 0);
                unsafe { store_wide_result(&Complex(x.wide, y.wide), &mut result) };
                result
            };
            compare_f32(re.single, s, ignore_re) && compare_f64(re.double, d, ignore_re) && re.wide.compare(w, ignore_re)
        }

        const SYMMETRY: Symmetry = Symmetry::$symmetry;
    };
}

#[cfg(cimag)]
real_function!("cimagf", "cimag", "cimagl", None);
#[cfg(creal)]
real_function!("crealf", "creal", "creall", None);
#[cfg(cabs)]
real_function!("cabsf", "cabs", "cabsl", Conjugate);
#[cfg(carg)]
real_function!("cargf", "carg", "cargl", None);
#[cfg(cacos)]
complex_function!("cacosf", "cacos", "cacosl", Conjugate);
#[cfg(cacosh)]
complex_function!("cacoshf", "cacosh", "cacoshl", Conjugate);
#[cfg(casin)]
complex_function!("casinf", "casin", "casinl", Odd);
#[cfg(casinh)]
complex_function!("casinhf", "casinh", "casinhl", Odd);
#[cfg(catan)]
complex_function!("catanf", "catan", "catanl", Odd);
#[cfg(catanh)]
complex_function!("catanhf", "catanh", "catanhl", Odd);
#[cfg(ccos)]
complex_function!("ccosf", "ccos", "ccosl", Even);
#[cfg(ccosh)]
complex_function!("ccoshf", "ccosh", "ccoshl", Even);
#[cfg(cexp)]
complex_function!("cexpf", "cexp", "cexpl", Conjugate);
#[cfg(clog)]
complex_function!("clogf", "clog", "clogl", Conjugate);
#[cfg(conj)]
complex_function!("conjf", "conj", "conjl", None);
#[cfg(cproj)]
complex_function!("cprojf", "cproj", "cprojl", None);
#[cfg(csin)]
complex_function!("csinf", "csin", "csinl", Odd);
#[cfg(csinh)]
complex_function!("csinhf", "csinh", "csinhl", Odd);
#[cfg(csqrt)]
complex_function!("csqrtf", "csqrt", "csqrtl", Conjugate);
#[cfg(ctan)]
complex_function!("ctanf", "ctan", "ctanl", Odd);
#[cfg(ctanh)]
complex_function!("ctanhf", "ctanh", "ctanhl", Odd);

#[cfg(not(cpow))]
fn check_variant(row: &Row) -> bool {
    let [x, y] = row.0;
    let [re, im] = row.1;
    let signs = row.2;
    if !matches(row.0, row.1, signs) {
        return false;
    }

    match SYMMETRY {
        Symmetry::None => true,
        Symmetry::Conjugate => matches([x, y.neg()], [re, im.neg()], signs),
        Symmetry::Odd => {
            matches([x, y.neg()], [re, im.neg()], signs)
                && matches([x.neg(), y.neg()], [re.neg(), im.neg()], signs)
                && matches([x.neg(), y], [re.neg(), im], signs)
        }
        Symmetry::Even => {
            matches([x, y.neg()], [re, im.neg()], signs)
                && matches([x.neg(), y.neg()], [re, im], signs)
                && matches([x.neg(), y], [re, im.neg()], signs)
        }
    }
}

#[unsafe(no_mangle)]
extern "C" fn main() -> i32 {
    #[cfg(cpow)]
    {
        77 // Upstream has no active assertions for cpow.
    }
    #[cfg(not(cpow))]
    {
        let mut status = 0;
        for (index, row) in complex_cases::ROWS.iter().enumerate() {
            if !check_variant(row) {
                unsafe { printf(c"complex CRT case %u failed\n".as_ptr(), index as u32) };
                status = 1;
            }
        }
        status
    }
}
