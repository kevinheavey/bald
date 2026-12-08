//! `bald-pe-run IMAGE [ARGS...]`: run IMAGE with this process's command line
//! after its own name, standard handles, environment and directory, and exit
//! with the image's main thread's exit code (see the crate's documentation).
//!
//! The image runs in a job that closes with this process, so killing the
//! launcher (a test's timeout) kills the image too. Once the main thread
//! exits, the rest of the process gets a short grace to finish (a detach
//! handler run by an `ExitProcess` on another thread) before it ends.

use std::ffi::{OsStr, c_void};
use std::os::windows::ffi::OsStrExt;

type Handle = *mut c_void;

#[repr(C)]
struct StartupInfo {
    cb: u32,
    reserved: *mut u16,
    desktop: *mut u16,
    title: *mut u16,
    position_and_size: [u32; 4],
    console_size: [u32; 2],
    fill_attribute: u32,
    flags: u32,
    show_window: u16,
    reserved2_size: u16,
    reserved2: *mut u8,
    std_input: Handle,
    std_output: Handle,
    std_error: Handle,
}

#[repr(C)]
struct ProcessInformation {
    process: Handle,
    thread: Handle,
    process_id: u32,
    thread_id: u32,
}

#[repr(C)]
struct BasicLimits {
    per_process_user_time: i64,
    per_job_user_time: i64,
    flags: u32,
    minimum_working_set: usize,
    maximum_working_set: usize,
    active_processes: u32,
    affinity: usize,
    priority_class: u32,
    scheduling_class: u32,
}

#[repr(C)]
struct ExtendedLimits {
    basic: BasicLimits,
    io_counters: [u64; 6],
    process_memory: usize,
    job_memory: usize,
    peak_process_memory: usize,
    peak_job_memory: usize,
}

const STARTF_USESTDHANDLES: u32 = 0x100;
const CREATE_SUSPENDED: u32 = 0x4;
const JOB_OBJECT_EXTENDED_LIMIT_INFORMATION: i32 = 9;
const JOB_OBJECT_LIMIT_KILL_ON_JOB_CLOSE: u32 = 0x2000;
const STD_INPUT_HANDLE: u32 = (-10i32).cast_unsigned();
const STD_OUTPUT_HANDLE: u32 = (-11i32).cast_unsigned();
const STD_ERROR_HANDLE: u32 = (-12i32).cast_unsigned();
const INFINITE: u32 = u32::MAX;
const GRACE_MS: u32 = 5000;

#[link(name = "kernel32")]
unsafe extern "system" {
    fn GetCommandLineW() -> *const u16;
    fn GetStdHandle(which: u32) -> Handle;
    fn CreateProcessW(
        application: *const u16,
        command_line: *mut u16,
        process_attributes: *const c_void,
        thread_attributes: *const c_void,
        inherit_handles: i32,
        flags: u32,
        environment: *const c_void,
        directory: *const u16,
        startup: *const StartupInfo,
        information: *mut ProcessInformation,
    ) -> i32;
    fn CreateJobObjectW(attributes: *const c_void, name: *const u16) -> Handle;
    fn SetInformationJobObject(job: Handle, class: i32, information: *const c_void, size: u32) -> i32;
    fn AssignProcessToJobObject(job: Handle, process: Handle) -> i32;
    fn ResumeThread(thread: Handle) -> u32;
    fn WaitForSingleObject(handle: Handle, milliseconds: u32) -> u32;
    fn GetExitCodeThread(thread: Handle, code: *mut u32) -> i32;
    fn TerminateProcess(process: Handle, code: u32) -> i32;
    fn GetLastError() -> u32;
}

fn wide(text: &OsStr) -> Vec<u16> {
    text.encode_wide().chain([0]).collect()
}

/// This process's command line after its own name: the image's, quoted as
/// the caller quoted it. The name ends as `CommandLineToArgvW` ends argv[0]:
/// at the closing quote of a quoted name, else at a space or tab.
fn image_command_line() -> Vec<u16> {
    let mut line = unsafe { GetCommandLineW() };
    let mut units = Vec::new();
    unsafe {
        while *line != 0 {
            units.push(*line);
            line = line.add(1);
        }
    }
    let (space, tab, quote) = (u16::from(b' '), u16::from(b'\t'), u16::from(b'"'));
    let end = if units.first() == Some(&quote) {
        units[1..].iter().position(|&unit| unit == quote).map_or(units.len(), |at| at + 2)
    } else {
        units.iter().position(|&unit| unit == space || unit == tab).unwrap_or(units.len())
    };
    let rest = &units[end..];
    let start = rest.iter().position(|&unit| unit != space && unit != tab).unwrap_or(rest.len());
    rest[start..].iter().copied().chain([0]).collect()
}

fn fail(what: &str) -> ! {
    eprintln!("bald-pe-run: {what} failed (error {})", unsafe { GetLastError() });
    std::process::exit(127);
}

fn main() {
    let Some(image) = std::env::args_os().nth(1) else {
        eprintln!("usage: bald-pe-run IMAGE [ARGS...]");
        std::process::exit(127);
    };
    let application = wide(&image);
    let mut command_line = image_command_line();
    let startup = StartupInfo {
        cb: u32::try_from(size_of::<StartupInfo>()).expect("STARTUPINFOW fits a u32"),
        reserved: std::ptr::null_mut(),
        desktop: std::ptr::null_mut(),
        title: std::ptr::null_mut(),
        position_and_size: [0; 4],
        console_size: [0; 2],
        fill_attribute: 0,
        flags: STARTF_USESTDHANDLES,
        show_window: 0,
        reserved2_size: 0,
        reserved2: std::ptr::null_mut(),
        std_input: unsafe { GetStdHandle(STD_INPUT_HANDLE) },
        std_output: unsafe { GetStdHandle(STD_OUTPUT_HANDLE) },
        std_error: unsafe { GetStdHandle(STD_ERROR_HANDLE) },
    };
    let mut process =
        ProcessInformation { process: std::ptr::null_mut(), thread: std::ptr::null_mut(), process_id: 0, thread_id: 0 };
    let created = unsafe {
        CreateProcessW(
            application.as_ptr(),
            command_line.as_mut_ptr(),
            std::ptr::null(),
            std::ptr::null(),
            1,
            CREATE_SUSPENDED,
            std::ptr::null(),
            std::ptr::null(),
            &raw const startup,
            &raw mut process,
        )
    };
    if created == 0 {
        fail(&format!("starting {}", image.display()));
    }
    // Without a job (one this process may not nest), the image still runs;
    // only a killed launcher would leave it behind.
    unsafe {
        let job = CreateJobObjectW(std::ptr::null(), std::ptr::null());
        if !job.is_null() {
            let mut limits: ExtendedLimits = std::mem::zeroed();
            limits.basic.flags = JOB_OBJECT_LIMIT_KILL_ON_JOB_CLOSE;
            let size = u32::try_from(size_of::<ExtendedLimits>()).expect("the limits fit a u32");
            if SetInformationJobObject(job, JOB_OBJECT_EXTENDED_LIMIT_INFORMATION, (&raw const limits).cast(), size)
                != 0
            {
                AssignProcessToJobObject(job, process.process);
            }
        }
    }
    if unsafe { ResumeThread(process.thread) } == u32::MAX {
        fail("resuming the image");
    }
    let mut code = 0u32;
    unsafe {
        WaitForSingleObject(process.thread, INFINITE);
        if GetExitCodeThread(process.thread, &raw mut code) == 0 {
            fail("reading the image's exit code");
        }
        // A process whose main thread was its last has exited already; one
        // left with only the loader's idle workers would linger 30 seconds.
        if WaitForSingleObject(process.process, GRACE_MS) != 0 {
            TerminateProcess(process.process, code);
            WaitForSingleObject(process.process, INFINITE);
        }
    }
    std::process::exit(code.cast_signed());
}
