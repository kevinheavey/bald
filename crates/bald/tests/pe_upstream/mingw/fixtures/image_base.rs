//! MinGW-w64 t_imagebase: compare the linker symbol with the loader's base.
#![no_std]

mod runtime;

unsafe extern "C" {
    static __ImageBase: u8;
}

unsafe extern "system" {
    fn GetModuleHandleW(name: *const u16) -> runtime::Handle;
}

#[unsafe(no_mangle)]
extern "C" fn main() -> i32 {
    let base = unsafe { GetModuleHandleW(core::ptr::null()) };
    runtime::check(base.cast_const().cast::<u8>() == &raw const __ImageBase);
    0
}
