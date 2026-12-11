//! MinGW-w64 t_safe_flush and libprocdetach.
#![no_std]

mod runtime;

#[cfg(not(dll))]
use core::ptr::null_mut;
use runtime::Handle;
#[cfg(not(dll))]
use runtime::check;

type Callback = extern "C" fn();

#[cfg(dll)]
static mut DETACH: Option<Callback> = None;

#[cfg(dll)]
#[unsafe(no_mangle)]
extern "C" fn lib_proc_detach_set_callback(callback: Callback) {
    unsafe { DETACH = Some(callback) };
}

#[cfg(dll)]
#[unsafe(no_mangle)]
extern "system" fn DllMain(_: Handle, reason: u32, _: Handle) -> i32 {
    if reason == runtime::PROCESS_DETACH {
        if let Some(callback) = unsafe { DETACH } {
            callback();
        }
    }
    1
}

#[cfg(not(dll))]
#[repr(C)]
struct CriticalSection {
    debug_info: Handle,
    lock_count: i32,
    recursion_count: i32,
    owning_thread: Handle,
    semaphore: Handle,
    spin_count: usize,
}

#[cfg(not(dll))]
static mut LOCK: core::mem::MaybeUninit<CriticalSection> = core::mem::MaybeUninit::uninit();

#[cfg(not(dll))]
unsafe extern "system" {
    fn InitializeCriticalSection(lock: *mut CriticalSection);
    fn EnterCriticalSection(lock: *mut CriticalSection);
    fn CreateEventA(attributes: Handle, manual_reset: i32, initial_state: i32, name: Handle) -> Handle;
    fn SetEvent(event: Handle) -> i32;
    fn Sleep(milliseconds: u32);
}

#[cfg(not(dll))]
unsafe extern "C" {
    fn lib_proc_detach_set_callback(callback: Callback);
    fn __acrt_iob_func(index: u32) -> Handle;
    fn setvbuf(stream: Handle, buffer: Handle, mode: i32, size: usize) -> i32;
    fn fputs(text: *const core::ffi::c_char, stream: Handle) -> i32;
    fn ferror(stream: Handle) -> i32;
}

#[cfg(not(dll))]
extern "system" fn worker(event: Handle) -> u32 {
    unsafe {
        EnterCriticalSection((&raw mut LOCK).cast());
        check(SetEvent(event) != 0);
        Sleep(runtime::INFINITE);
    }
    1
}

#[cfg(not(dll))]
extern "C" fn acquire_at_detach() {
    unsafe { EnterCriticalSection((&raw mut LOCK).cast()) };
}

#[cfg(not(dll))]
#[unsafe(no_mangle)]
extern "C" fn main() -> i32 {
    unsafe {
        InitializeCriticalSection((&raw mut LOCK).cast());
        let event = CreateEventA(null_mut(), 1, 0, null_mut());
        check(!event.is_null());
        let worker = runtime::CreateThread(null_mut(), 0, worker, event, 0, null_mut());
        check(!worker.is_null());
        check(runtime::WaitForSingleObject(event, runtime::INFINITE) == 0);
        check(runtime::CloseHandle(event) != 0 && runtime::CloseHandle(worker) != 0);

        lib_proc_detach_set_callback(acquire_at_detach);
        let stdout = __acrt_iob_func(1);
        check(setvbuf(stdout, null_mut(), 0, 4096) == 0); // _IOFBF
        check(fputs(c"hello world!".as_ptr(), stdout) >= 0);
        check(ferror(stdout) == 0);
    }
    // Worker dies while holding LOCK. The DLL attempts to acquire it during
    // shutdown, so the CRT must already have flushed the buffered bytes.
    0
}
