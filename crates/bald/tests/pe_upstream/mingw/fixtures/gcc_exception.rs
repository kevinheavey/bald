//! MinGW-w64 t_excpt_gcc_cpp: GCC exception codes on each thread startup path.
#![no_std]

mod runtime;

use core::ptr::{null, null_mut};
use runtime::{Handle, check};

#[repr(C)]
struct ExceptionRecord {
    code: u32,
    flags: u32,
    next: *const ExceptionRecord,
    address: Handle,
    count: u32,
    arguments: [usize; 15],
}

#[repr(C)]
struct ExceptionPointers {
    record: *const ExceptionRecord,
    context: Handle,
}

unsafe extern "system" {
    fn RaiseException(code: u32, flags: u32, count: u32, args: *const usize);
    fn UnhandledExceptionFilter(exception: *const ExceptionPointers) -> i32;
    fn SetErrorMode(mode: u32) -> u32;
    fn ExitThread(status: u32) -> !;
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
    fn _beginthread(entry: extern "C" fn(Handle), stack_size: u32, argument: Handle) -> usize;
}

extern "system" fn test(_: Handle) -> u32 {
    const GCC_MAGIC: u32 = 0x0047_4343;
    const THROW: u32 = 0x2000_0000 | GCC_MAGIC;
    const FORCED: u32 = 0x2200_0000 | GCC_MAGIC;
    for code in [THROW, FORCED] {
        unsafe { RaiseException(code, 0, 0, null()) };
    }
    for code in [THROW, FORCED] {
        let record =
            ExceptionRecord { code, flags: 0, next: null(), address: null_mut(), count: 0, arguments: [0; 15] };
        let pointers = ExceptionPointers { record: &record, context: null_mut() };
        unsafe { UnhandledExceptionFilter(&pointers) };
    }
    0
}

extern "C" fn thread_begin(argument: Handle) {
    // Returning through _beginthread would close the handle before main
    // can inspect its exit status.
    unsafe { ExitThread(test(argument)) };
}

fn join(handle: Handle) {
    check(!handle.is_null() && handle as isize != -1);
    check(unsafe { runtime::WaitForSingleObject(handle, runtime::INFINITE) } == 0);
    let mut code = 1;
    check(unsafe { runtime::GetExitCodeThread(handle, &mut code) } != 0 && code == 0);
    check(unsafe { runtime::CloseHandle(handle) } != 0);
}

#[unsafe(no_mangle)]
extern "C" fn main() -> i32 {
    unsafe { SetErrorMode(2) };
    check(test(null_mut()) == 0);
    runtime::thread(test, null_mut());
    join(unsafe { _beginthreadex(null_mut(), 0, test, null_mut(), 0, null_mut()) } as Handle);
    join(unsafe { _beginthread(thread_begin, 0, null_mut()) } as Handle);
    0
}
