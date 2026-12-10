//! MinGW-w64 floating-point startup environment and reset variants.
#![no_std]

mod runtime;

use core::arch::asm;
use runtime::check;

#[repr(C)]
#[derive(Clone, Copy, PartialEq)]
struct Env {
    control: u32,
    status: u32,
}

unsafe extern "C" {
    static __mingw_fe_dfl_env: Env;
    fn fegetenv(env: *mut Env) -> i32;
    fn fesetenv(env: *const Env) -> i32;
    fn fegetround() -> i32;
    fn fesetround(mode: i32) -> i32;
    fn feenableexcept(mask: i32) -> i32;
    fn fegetexcept() -> i32;
    fn feraiseexcept(mask: i32) -> i32;
    fn fetestexcept(mask: i32) -> i32;
}

fn x87_control() -> u16 {
    let mut word = 0u16;
    unsafe { asm!("fnstcw [{out}]", out = in(reg) &mut word, options(nostack, preserves_flags)) };
    word
}

fn set_x87_control(word: u16) {
    unsafe { asm!("fldcw [{word}]", word = in(reg) &word, options(nostack, preserves_flags, readonly)) }
}

fn mxcsr() -> u32 {
    let mut csr = 0u32;
    unsafe { asm!("stmxcsr [{out}]", out = in(reg) &mut csr, options(nostack, preserves_flags)) };
    csr
}

fn set_mxcsr(csr: u32) {
    unsafe { asm!("ldmxcsr [{csr}]", csr = in(reg) &csr, options(nostack, preserves_flags, readonly)) }
}

fn perturb() {
    unsafe {
        check(fesetround(0x300) == 0); // FE_TOWARDZERO
        check(feenableexcept(0x08 | 0x10) != -1); // FE_DIVBYZERO | FE_INVALID
        check(feraiseexcept(1) == 0); // FE_INEXACT
    }
    set_x87_control(x87_control() & !0x0300);
    set_mxcsr(mxcsr() | 0x8048);
}

fn check_default() {
    let control = if cfg!(fp4) {
        0x007f
    } else if cfg!(fp8) {
        0x027f
    } else {
        0x037f
    };
    check(x87_control() == control && mxcsr() == 0x1f80);
    check(unsafe { fegetround() == 0 && fegetexcept() == 0 && fetestexcept(0x1f) == 0 });
}

#[unsafe(no_mangle)]
extern "C" fn main() -> i32 {
    let mut env = Env { control: 0, status: 0 };
    let default = &raw const __mingw_fe_dfl_env;
    unsafe {
        check(fegetenv(&mut env) == 0 && env == *default);
        perturb();
        check(fesetenv(default) == 0);
        check_default();

        let word = (x87_control() & !0x0f3f) | 0x0300;
        set_x87_control(word);
        set_mxcsr(0);
        let saved = fegetenv(&mut env);
        let reset = fesetenv(default);
        let restored = fesetenv(&env);
        let control = x87_control();
        let mxcsr = mxcsr();
        let last_reset = fesetenv(default);
        check(saved == 0 && reset == 0 && restored == 0 && last_reset == 0);
        check(control == word && mxcsr == 0);

        let copy = *default;
        perturb();
        check(fesetenv(&copy) == 0);
        check_default();
    }
    0
}
