#![no_std]

#[cfg(load_at_runtime)]
use core::ffi::c_void;
#[cfg(check_argv)]
use core::ffi::{CStr, c_char};

unsafe extern "C" {
    fn write(fd: i32, buf: *const u8, count: usize) -> isize;
    #[cfg(load_at_runtime)]
    fn dlopen(name: *const u8, flags: i32) -> *mut c_void;
    #[cfg(load_at_runtime)]
    fn dlclose(handle: *mut c_void) -> i32;
}

fn print(bytes: &[u8]) {
    // Every slice comes from a string literal or the loader's argv.
    unsafe { write(1, bytes.as_ptr(), bytes.len()) };
}

#[cfg(not(check_argv))]
mod trace {
    use super::print;

    #[cfg(dso)]
    const PREFIX: &[u8] = b"DSO ";
    #[cfg(not(dso))]
    const PREFIX: &[u8] = b"";

    macro_rules! callbacks {
        ($($name:ident => $line:literal),+ $(,)?) => {
            $(extern "C" fn $name() { print(PREFIX); print($line); })+
        };
    }

    #[cfg(not(dso))]
    callbacks!(
        pre0 => b"preinit array 0\n",
        pre1 => b"preinit array 1\n",
        pre2 => b"preinit array 2\n",
    );
    callbacks!(
        init => b"init\n",
        init0 => b"init array 0\n",
        init1 => b"init array 1\n",
        init2 => b"init array 2\n",
        fini => b"fini\n",
        fini0 => b"fini array 0\n",
        fini1 => b"fini array 1\n",
        fini2 => b"fini array 2\n",
    );

    type Entry = extern "C" fn();

    #[cfg(not(dso))]
    #[used]
    #[unsafe(link_section = ".preinit_array")]
    static PREINIT: [Entry; 3] = [pre0, pre1, pre2];
    #[used]
    #[unsafe(link_section = ".init_array.01000")]
    static EARLY_INIT: Entry = init;
    #[used]
    #[unsafe(link_section = ".fini_array.01000")]
    static LATE_FINI: Entry = fini;
    #[used]
    #[unsafe(link_section = ".init_array")]
    static INIT: [Entry; 3] = [init0, init1, init2];
    #[used]
    #[unsafe(link_section = ".fini_array")]
    static FINI: [Entry; 3] = [fini0, fini1, fini2];
}

#[cfg(check_argv)]
mod argv {
    use super::{CStr, c_char, print};

    fn basename(prefix: &[u8], argc: i32, argv: *const *const c_char) {
        if argc < 1 || argv.is_null() {
            return;
        }
        // glibc passes the process's argc and argv to these callbacks.
        let arg0 = unsafe { *argv };
        if arg0.is_null() {
            return;
        }
        let path = unsafe { CStr::from_ptr(arg0) }.to_bytes();
        if let Some(name) = path.rsplit(|&byte| byte == b'/').next() {
            print(prefix);
            print(name);
            print(b"\n");
        }
    }

    #[cfg(not(dso))]
    extern "C" fn preinit(argc: i32, argv: *const *const c_char) {
        basename(b"preinit array in executable: ", argc, argv);
    }

    extern "C" fn init(argc: i32, argv: *const *const c_char) {
        #[cfg(dso)]
        let prefix = b"init array in DSO: ";
        #[cfg(not(dso))]
        let prefix = b"init array in executable: ";
        basename(prefix, argc, argv);
    }

    type Entry = extern "C" fn(i32, *const *const c_char);

    #[cfg(not(dso))]
    #[used]
    #[unsafe(link_section = ".preinit_array")]
    static PREINIT: Entry = preinit;
    #[used]
    #[unsafe(link_section = ".init_array")]
    static INIT: Entry = init;
}

#[cfg(not(dso))]
#[unsafe(no_mangle)]
extern "C" fn main() -> i32 {
    #[cfg(load_at_runtime)]
    {
        // The test supplies this DSO beside the executable.
        let handle = unsafe { dlopen(c"arrays.so".as_ptr().cast(), 1) };
        if handle.is_null() {
            return 1;
        }
        return unsafe { dlclose(handle) };
    }
    #[cfg(not(load_at_runtime))]
    0
}
