//! MinGW-w64 t_crtxp_callback_order and libcrtxp.
#![no_std]

mod runtime;

use core::sync::atomic::{AtomicBool, AtomicU32, Ordering::Relaxed};
use runtime::check;

static CALLED: AtomicU32 = AtomicU32::new(0);
static MAIN_SUCCESS: AtomicBool = AtomicBool::new(false);

fn called(bit: u32) {
    check(CALLED.fetch_or(bit, Relaxed) & bit == 0);
}

// Every initializer registers its own atexit callback. The final
// pre-terminator asserts exactly one call to each registered function.
macro_rules! register {
    ($register:ident, $callback:ident, $bit:expr) => {
        extern "C" fn $callback() {
            called(1 << $bit);
        }

        fn $register() {
            check(unsafe { runtime::atexit($callback) } == 0);
        }
    };
}

macro_rules! initializer {
    ($slot:ident, $section:literal, $init:ident, $register:ident, $callback:ident, $bit:literal) => {
        register!($register, $callback, $bit);

        extern "C" fn $init() {
            $register();
        }

        #[used]
        #[unsafe(link_section = $section)]
        static $slot: extern "C" fn() = $init;
    };
}

macro_rules! c_initializer {
    ($slot:ident, $section:literal, $init:ident, $register:ident, $callback:ident, $bit:literal) => {
        register!($register, $callback, $bit);

        extern "C" fn $init() -> i32 {
            $register();
            0
        }

        #[used]
        #[unsafe(link_section = $section)]
        static $slot: extern "C" fn() -> i32 = $init;
    };
}

macro_rules! terminator {
    ($slot:ident, $section:literal, $callback:ident, $bit:literal) => {
        extern "C" fn $callback() {
            called(1 << $bit);
        }

        #[used]
        #[unsafe(link_section = $section)]
        static $slot: extern "C" fn() = $callback;
    };
}

c_initializer!(XIB, ".CRT$XIB", xib, register_xib, exit_xib, 0);
c_initializer!(XIY, ".CRT$XIY", xiy, register_xiy, exit_xiy, 1);
initializer!(XCB, ".CRT$XCB", xcb, register_xcb, exit_xcb, 2);
initializer!(XCY, ".CRT$XCY", xcy, register_xcy, exit_xcy, 3);
initializer!(CTOR_101, ".ctors.65434", ctor_101, register_101, exit_101, 4);
initializer!(CTOR_65535, ".ctors.00000", ctor_65535, register_65535, exit_65535, 5);
initializer!(CTOR, ".ctors", ctor, register_ctor, exit_ctor, 6);
register!(register_main, exit_main, 7);
terminator!(DTOR_101, ".dtors.65434", dtor_101, 8);
terminator!(DTOR_65535, ".dtors.00000", dtor_65535, 9);
terminator!(DTOR, ".dtors", dtor, 10);
terminator!(XPB, ".CRT$XPB", xpb, 11);

#[cfg(dll)]
static FINISHED: core::sync::atomic::AtomicPtr<u32> = core::sync::atomic::AtomicPtr::new(core::ptr::null_mut());

extern "C" fn xpw() {
    check(MAIN_SUCCESS.load(Relaxed) && CALLED.load(Relaxed) == (1 << 12) - 1);
    #[cfg(dll)]
    {
        let pointer = FINISHED.load(Relaxed);
        check(!pointer.is_null());
        unsafe { *pointer = 1 };
    }

    #[cfg(not(dll))]
    {
        runtime::write_stdout(b"all callbacks ran\r\n");
        runtime::terminate(0);
    }
}

#[used]
#[unsafe(link_section = ".CRT$XPW")]
static XPW: extern "C" fn() = xpw;

#[cfg(dll)]
#[unsafe(no_mangle)]
extern "system" fn DllMain(_: runtime::Handle, reason: u32, _: runtime::Handle) -> i32 {
    if reason == runtime::PROCESS_ATTACH {
        register_main();
    } else if reason == runtime::PROCESS_DETACH {
        MAIN_SUCCESS.store(true, Relaxed);
    }
    1
}

#[cfg(dll)]
#[unsafe(no_mangle)]
extern "C" fn setvar(finished: *mut u32) {
    FINISHED.store(finished, Relaxed);
}

#[cfg(not(dll))]
#[unsafe(no_mangle)]
extern "C" fn main() -> i32 {
    register_main();
    let dll = runtime::load(c"libcrtxp.dll");
    let setvar: extern "C" fn(*mut u32) = unsafe { core::mem::transmute(runtime::symbol(dll, c"setvar")) };
    let mut finished = 0;
    setvar(&mut finished);
    check(unsafe { runtime::FreeLibrary(dll) } != 0);
    check(finished == 1);
    MAIN_SUCCESS.store(true, Relaxed);
    1 // If XPW is missing, the process exits with failure.
}
