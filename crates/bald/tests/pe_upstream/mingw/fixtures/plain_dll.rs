//! Small CRT-linked DLLs for t_nontls_dll and t_noatexit_dll.
#![no_std]

mod runtime;

#[cfg(not(noatexit))]
#[unsafe(no_mangle)]
extern "C" fn function() -> i32 {
    42
}

#[cfg(noatexit)]
unsafe extern "C" {
    static __mingw_dll_atexit_table_func_ptr: Option<extern "C" fn(i32) -> i32>;
}

#[cfg(noatexit)]
#[unsafe(no_mangle)]
extern "C" fn is_atexit_included() -> i32 {
    i32::from(unsafe { __mingw_dll_atexit_table_func_ptr.is_some() })
}
