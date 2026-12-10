//! MinGW-w64 expected-failure integer and null-pointer fault programs.
#![no_std]

mod runtime;

use core::arch::asm;
use core::ptr::null_mut;
use runtime::{Handle, check};

type Filter = extern "system" fn(*const ExceptionPointers) -> i32;

#[repr(C)]
struct ExceptionPointers {
    record: *const ExceptionRecord,
    context: Handle,
}

#[repr(C)]
struct ExceptionRecord {
    code: u32,
    flags: u32,
}

unsafe extern "system" {
    fn SetUnhandledExceptionFilter(handler: Option<Filter>) -> Option<Filter>;
    fn SetErrorMode(mode: u32) -> u32;
}

unsafe extern "C" {
    fn _beginthreadex(
        security: Handle,
        stack_size: u32,
        entry: extern "system" fn(Handle) -> u32,
        argument: Handle,
        flags: u32,
        id: *mut u32,
    ) -> usize;
}

extern "system" fn fault(record: *const ExceptionPointers) -> i32 {
    let code = unsafe { (*(*record).record).code };
    // Keep the exception as the exit status and bypass the crash reporter.
    runtime::terminate(code)
}

extern "system" fn trigger(_: Handle) -> u32 {
    unsafe {
        if cfg!(null_fault) {
            asm!("mov byte ptr [{p}], 0", p = in(reg) 0usize, options(nostack));
        } else {
            let (numerator, divisor) = if cfg!(division_overflow) { (i32::MIN, -1) } else { (100, 0) };
            asm!(
                "cdq", "idiv ecx",
                inlateout("eax") numerator => _, in("ecx") divisor, out("edx") _,
                options(nostack, nomem),
            );
        }
    }
    0
}

#[unsafe(no_mangle)]
extern "C" fn main() -> i32 {
    unsafe {
        SetErrorMode(0x0002);
        SetUnhandledExceptionFilter(Some(fault));
    }
    if cfg!(worker) {
        let handle = unsafe { _beginthreadex(null_mut(), 0, trigger, null_mut(), 0, null_mut()) } as Handle;
        check(!handle.is_null());
        check(unsafe { runtime::WaitForSingleObject(handle, runtime::INFINITE) } == 0);
        let mut code = 0;
        check(unsafe { runtime::GetExitCodeThread(handle, &mut code) } != 0);
        check(unsafe { runtime::CloseHandle(handle) } != 0);
        code as i32
    } else {
        trigger(null_mut()) as i32
    }
}
