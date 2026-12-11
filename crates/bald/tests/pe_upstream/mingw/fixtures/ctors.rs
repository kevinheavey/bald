//! MinGW-w64 t_global_ctors and libglbctors.
#![no_std]

mod runtime;

use core::ptr::null_mut;
use core::sync::atomic::{AtomicPtr, AtomicU32, Ordering::Relaxed};
use runtime::check;

static CONSTRUCTORS: AtomicU32 = AtomicU32::new(0);
static DESTRUCTORS: AtomicU32 = AtomicU32::new(0);
static DLL_DESTRUCTORS: AtomicPtr<u32> = AtomicPtr::new(null_mut());

extern "C" fn ctor() {
    CONSTRUCTORS.fetch_add(1, Relaxed);
}

extern "C" fn dtor() {
    check(DESTRUCTORS.fetch_add(1, Relaxed) == 0);
    let counter = DLL_DESTRUCTORS.load(Relaxed);
    if !counter.is_null() {
        unsafe { *counter += 1 };
    } else {
        runtime::write_stdout(b"executable destructor\r\n");
    }
}

#[used]
#[unsafe(link_section = ".ctors")]
static CONSTRUCTOR: extern "C" fn() = ctor;

#[used]
#[unsafe(link_section = ".dtors")]
static DESTRUCTOR: extern "C" fn() = dtor;

#[cfg(dll)]
#[unsafe(no_mangle)]
extern "C" fn get_ctor_count() -> u32 {
    CONSTRUCTORS.load(Relaxed)
}

#[cfg(dll)]
#[unsafe(no_mangle)]
extern "C" fn set_dtor_count_var(pointer: *mut u32) {
    DLL_DESTRUCTORS.store(pointer, Relaxed);
}

#[cfg(not(dll))]
#[unsafe(no_mangle)]
extern "C" fn main() -> i32 {
    let module = runtime::load(c"libglbctors.dll");
    let count: extern "C" fn() -> u32 = unsafe { core::mem::transmute(runtime::symbol(module, c"get_ctor_count")) };
    let set: extern "C" fn(*mut u32) = unsafe { core::mem::transmute(runtime::symbol(module, c"set_dtor_count_var")) };
    check(count() == 1);
    let mut dll_destructors = 0;
    set(&mut dll_destructors);
    check(unsafe { runtime::FreeLibrary(module) } != 0);
    check(dll_destructors == 1);
    check(CONSTRUCTORS.load(Relaxed) == 1 && DESTRUCTORS.load(Relaxed) == 0);
    0
}
