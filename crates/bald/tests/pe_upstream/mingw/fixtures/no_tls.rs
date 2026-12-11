//! MinGW-w64 t_nontls_exe and t_nontls_dll: inspect the loaded PE headers.
#![no_std]

mod runtime;

use core::ptr::read_unaligned;
use runtime::check;

unsafe extern "C" {
    static __ImageBase: u8;
}

fn check_no_tls(base: *const u8) {
    let u16_at = |offset| unsafe { read_unaligned(base.add(offset).cast::<u16>()) };
    let u32_at = |offset| unsafe { read_unaligned(base.add(offset).cast::<u32>()) };
    check(u16_at(0) == 0x5a4d); // MZ
    let nt = u32_at(0x3c) as usize;
    check(u32_at(nt) == 0x4550); // PE
    let optional_size = usize::from(u16_at(nt + 20));
    let optional = nt + 24;
    check(u16_at(optional) == 0x20b);
    check(optional_size >= 112);
    let count = u32_at(optional + 108) as usize;
    check(count <= (optional_size - 112) / 8);
    if count > 9 {
        let tls = optional + 112 + 9 * 8;
        check(u32_at(tls) == 0 && u32_at(tls + 4) == 0);
    }
}

#[unsafe(no_mangle)]
extern "C" fn main() -> i32 {
    if cfg!(dll) {
        let module = runtime::load(c"libnontls.dll");
        let pointer = runtime::symbol(module, c"function");
        let function: extern "C" fn() -> i32 = unsafe { core::mem::transmute(pointer) };
        check(function() == 42);
        check_no_tls(module.cast::<u8>());
        check(unsafe { runtime::FreeLibrary(module) } != 0);
    } else {
        check_no_tls((&raw const __ImageBase).cast::<u8>());
    }
    0
}
