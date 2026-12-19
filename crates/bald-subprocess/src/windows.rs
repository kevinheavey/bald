//! Early exit without fork: the first process re-runs this command as a
//! worker and waits. The worker links; once the outputs are published it
//! sends one byte and lets go of the caller's standard handles, and the
//! first process exits at once. The worker's teardown (the kernel freeing
//! a large link's committed memory takes seconds) is off the build's path.
//!
//! The worker is told by [`WORKER`]: the inherited pipe handle, the
//! first process's ID and the caller's standard handles it inherited. A worker whose first process dies before the link
//! completes (a cancelled build) stops too, clearing its working files.
use std::path::Path;
use std::sync::atomic::{AtomicBool, Ordering};
use windows_sys::Win32::Foundation::{
    CloseHandle, GENERIC_WRITE, GetHandleInformation, HANDLE, HANDLE_FLAG_INHERIT, INVALID_HANDLE_VALUE,
    SetHandleInformation,
};
use windows_sys::Win32::Security::SECURITY_ATTRIBUTES;
use windows_sys::Win32::Storage::FileSystem::{
    CreateFileW, FILE_SHARE_READ, FILE_SHARE_WRITE, OPEN_EXISTING, ReadFile, WriteFile,
};
use windows_sys::Win32::System::Console::{GetStdHandle, STD_ERROR_HANDLE, STD_OUTPUT_HANDLE, SetStdHandle};
use windows_sys::Win32::System::Pipes::CreatePipe;
use windows_sys::Win32::System::Threading::{INFINITE, OpenProcess, PROCESS_SYNCHRONIZE, WaitForSingleObject};

/// `<pipe handle>:<first process ID>:<caller's handles, comma-separated>`,
/// set for the worker only.
const WORKER: &str = bald_env::Var::InternalEarlyExitWorker.name();

#[derive(Clone, Copy)]
pub(super) struct NotifyPipe(pub(super) usize);
#[derive(PartialEq)]
struct InheritedCallerHandle(usize);

enum WorkerLaunch {
    ExplicitHandles(NotifyPipe),
    InheritAll(NotifyPipe),
}

impl WorkerLaunch {
    fn spawn(self, program: &Path) -> Option<Child> {
        match self {
            // No caller handles accompany the explicit list. Their numeric
            // values could identify unrelated files in the worker.
            Self::ExplicitHandles(pipe) => spawn_worker(program, pipe, &[]),
            Self::InheritAll(pipe) => spawn_inheriting(program, pipe, &caller_handles()),
        }
    }
}

impl InheritedCallerHandle {
    fn close(self, pipe: NotifyPipe, ours: &[usize]) {
        if self.0 != 0 && self.0 != pipe.0 && !ours.contains(&self.0) {
            // SAFETY: the parent lists only inheritable handles, once each.
            unsafe { CloseHandle(self.0 as HANDLE) };
        }
    }
}
struct ParentPid(u32);

impl NotifyPipe {
    fn payload(self, callers: &[InheritedCallerHandle]) -> String {
        use std::fmt::Write as _;
        let mut value = format!("{}:{}:", self.0, std::process::id());
        for (index, caller) in callers.iter().enumerate() {
            if index != 0 {
                value.push(',');
            }
            write!(value, "{}", caller.0).unwrap();
        }
        value
    }
}

/// Set once the first process has been released: its exit no longer stops
/// the worker.
static RELEASED: AtomicBool = AtomicBool::new(false);

/// In the first process: run the worker and exit with it, or as soon as it
/// reports the link complete. In the worker: the handle to report on.
/// `None` links in this process (spawning failed, or an older parent).
pub fn early_exit(output: &Path, worth: bool) -> Option<NotifyPipe> {
    if let Some(value) = bald_env::get(bald_env::Var::InternalEarlyExitWorker) {
        // SAFETY: the CLI calls this before it starts any thread, so no
        // other thread reads the environment; nested tools must not see it.
        unsafe { bald_env::remove(bald_env::Var::InternalEarlyExitWorker) };
        return worker(value.to_str()?, output);
    }
    if worth { first(output) } else { None }
}

fn worker(value: &str, output: &Path) -> Option<NotifyPipe> {
    let mut fields = value.split(':');
    let (handle, parent) = (fields.next()?, fields.next()?);
    let (pipe, parent) = (NotifyPipe(handle.parse().ok()?), ParentPid(parent.parse().ok()?));
    // The caller's own standard handles came along with every inheritable
    // handle of the first process, beside the copies this process uses as
    // its standard output and error. A caller reading its pipes to their
    // end would wait for this process to exit: close those copies now.
    let ours = [STD_OUTPUT_HANDLE, STD_ERROR_HANDLE].map(|which| unsafe { GetStdHandle(which) } as usize);
    for caller in fields.next().unwrap_or("").split(',').filter_map(|h| h.parse::<usize>().ok()) {
        InheritedCallerHandle(caller).close(pipe, &ours);
    }
    // SAFETY: plain Win32 calls on a process ID; a null result is checked.
    let process = unsafe { OpenProcess(PROCESS_SYNCHRONIZE, 0, parent.0) };
    if process.is_null() {
        // The first process is already gone: nobody waits for this link.
        std::process::exit(1);
    }
    let (process, output) = (process as usize, output.to_path_buf());
    std::thread::spawn(move || {
        // SAFETY: the handle stays open for this thread's lifetime.
        unsafe { WaitForSingleObject(process as HANDLE, INFINITE) };
        if !RELEASED.load(Ordering::Acquire) {
            bald_output_stage::clear_leftovers(&output, std::process::id());
            std::process::exit(1);
        }
    });
    Some(pipe)
}

fn first(output: &Path) -> Option<NotifyPipe> {
    let program = std::env::current_exe().ok()?;
    let (mut read, mut write): (HANDLE, HANDLE) = (std::ptr::null_mut(), std::ptr::null_mut());
    let inherit = SECURITY_ATTRIBUTES {
        nLength: std::mem::size_of::<SECURITY_ATTRIBUTES>() as u32,
        lpSecurityDescriptor: std::ptr::null_mut(),
        bInheritHandle: 1,
    };
    // SAFETY: out-pointers to locals; the read end is made private below.
    if unsafe { CreatePipe(&mut read, &mut write, &inherit, 0) } == 0 {
        return None;
    }
    // SAFETY: `read` is a valid handle just created.
    unsafe { SetHandleInformation(read, HANDLE_FLAG_INHERIT, 0) };
    let pipe = NotifyPipe(write as usize);
    let spawned =
        WorkerLaunch::ExplicitHandles(pipe).spawn(&program).or_else(|| WorkerLaunch::InheritAll(pipe).spawn(&program));
    // SAFETY: only the worker holds the write end from here on.
    unsafe { CloseHandle(write) };
    let Some(mut child) = spawned else {
        // SAFETY: `read` is ours and no longer used.
        unsafe { CloseHandle(read) };
        return None;
    };
    let mut byte = 0u8;
    let mut read_bytes = 0u32;
    // SAFETY: one byte into a local; EOF or a broken pipe ends the wait.
    let reported = unsafe { ReadFile(read, (&raw mut byte).cast(), 1, &mut read_bytes, std::ptr::null_mut()) };
    if reported != 0 && read_bytes == 1 {
        // The outputs are published and the worker no longer writes to the
        // caller's console or pipes.
        std::process::exit(0);
    }
    let status = child.wait();
    // A worker killed outright leaves its working files behind.
    if status != 0 && status as u32 >= 0xC000_0000 {
        bald_output_stage::clear_leftovers(output, child.id());
    }
    std::process::exit(status);
}

enum Child {
    /// Inheriting only the handles it needs (`spawn_worker`).
    Own { process: HANDLE, id: u32 },
    /// Spawned by std when `spawn_worker` could not.
    Std(std::process::Child),
}

impl Child {
    fn id(&self) -> u32 {
        match self {
            Child::Own { id, .. } => *id,
            Child::Std(child) => child.id(),
        }
    }

    fn wait(&mut self) -> i32 {
        use windows_sys::Win32::System::Threading::GetExitCodeProcess;
        match self {
            Child::Own { process, .. } => {
                let mut code = 1u32;
                // SAFETY: a process handle this process owns.
                unsafe {
                    WaitForSingleObject(*process, INFINITE);
                    GetExitCodeProcess(*process, &mut code);
                }
                code as i32
            }
            Child::Std(child) => child.wait().ok().and_then(|status| status.code()).unwrap_or(1),
        }
    }
}

fn caller_handles() -> Vec<InheritedCallerHandle> {
    // The caller's standard output and error, when the worker inherits them
    // as they are: spawning gives it copies of its own to write to.
    let mut callers: Vec<InheritedCallerHandle> = [STD_OUTPUT_HANDLE, STD_ERROR_HANDLE]
        .into_iter()
        .filter_map(|which| {
            // SAFETY: a query of this process's standard handle and its flags.
            let handle = unsafe { GetStdHandle(which) };
            let mut flags = 0u32;
            (!handle.is_null()
                && handle != INVALID_HANDLE_VALUE
                && unsafe { GetHandleInformation(handle, &mut flags) } != 0
                && flags & HANDLE_FLAG_INHERIT != 0)
                .then_some(InheritedCallerHandle(handle as usize))
        })
        .collect();
    callers.dedup();
    callers
}

fn spawn_inheriting(program: &Path, pipe: NotifyPipe, callers: &[InheritedCallerHandle]) -> Option<Child> {
    std::process::Command::new(program)
        .args(std::env::args_os().skip(1))
        .env(WORKER, pipe.payload(callers))
        .spawn()
        .ok()
        .map(Child::Std)
}

/// Run this command again as the worker (see [`WORKER`]),
/// inheriting only `pipe` and copies of this process's standard handles.
/// std's spawn hands down every inheritable handle, which includes handles
/// a caller passed down to this process without naming them: rustc's own
/// pipes to cargo, inheritable in rustc and so in its linker. The worker
/// kept them open after releasing this process, until its teardown ended,
/// and cargo waited that long for rustc's output: an edit of ruff's dev
/// build took 5.2 s instead of 2.2 with /INCREMENTAL, and 2.6 s instead of
/// 2.2 without. `None` if spawning fails.
fn spawn_worker(program: &Path, pipe: NotifyPipe, callers: &[InheritedCallerHandle]) -> Option<Child> {
    use std::os::windows::ffi::OsStrExt as _;
    use windows_sys::Win32::Foundation::{DUPLICATE_SAME_ACCESS, DuplicateHandle};
    use windows_sys::Win32::System::Console::STD_INPUT_HANDLE;
    use windows_sys::Win32::System::Environment::{GetCommandLineW, SetEnvironmentVariableW};
    use windows_sys::Win32::System::Threading::{
        CreateProcessW, DeleteProcThreadAttributeList, EXTENDED_STARTUPINFO_PRESENT, GetCurrentProcess,
        InitializeProcThreadAttributeList, LPPROC_THREAD_ATTRIBUTE_LIST, PROC_THREAD_ATTRIBUTE_HANDLE_LIST,
        PROCESS_INFORMATION, STARTF_USESTDHANDLES, STARTUPINFOEXW, UpdateProcThreadAttribute,
    };
    let wide = |text: &std::ffi::OsStr| text.encode_wide().chain([0]).collect::<Vec<u16>>();
    // Inheritable copies of the standard handles, as std's spawn makes.
    let standard = [STD_INPUT_HANDLE, STD_OUTPUT_HANDLE, STD_ERROR_HANDLE].map(|which| {
        // SAFETY: duplicates this process's own standard handle, if any.
        unsafe {
            let handle = GetStdHandle(which);
            let mut copy = std::ptr::null_mut();
            if handle.is_null()
                || handle == INVALID_HANDLE_VALUE
                || DuplicateHandle(
                    GetCurrentProcess(),
                    handle,
                    GetCurrentProcess(),
                    &mut copy,
                    0,
                    1,
                    DUPLICATE_SAME_ACCESS,
                ) == 0
            {
                std::ptr::null_mut()
            } else {
                copy
            }
        }
    });
    let mut inherit: Vec<HANDLE> = standard.iter().copied().filter(|handle| !handle.is_null()).collect();
    inherit.push(pipe.0 as HANDLE);
    let mut size = 0usize;
    // SAFETY: the first call only reports the list's size.
    unsafe { InitializeProcThreadAttributeList(std::ptr::null_mut(), 1, 0, &mut size) };
    let mut list = vec![0u64; size.div_ceil(8)];
    let attributes = list.as_mut_ptr() as LPPROC_THREAD_ATTRIBUTE_LIST;
    // This process's own command line, unquoted and requoted by nothing.
    // CreateProcessW may write to it.
    let mut command: Vec<u16> = unsafe {
        // SAFETY: the process's command line, NUL-terminated and unchanging.
        let line = GetCommandLineW();
        std::slice::from_raw_parts(line, (0..).take_while(|&i| *line.add(i) != 0).count() + 1).to_vec()
    };
    let (name, value) = (wide(WORKER.as_ref()), wide(pipe.payload(callers).as_ref()));
    let mut information = PROCESS_INFORMATION::default();
    // SAFETY: the list lives in `list` until deleted below; `inherit` and the
    // startup record outlive the call. The CLI runs this before any thread
    // starts, so no other thread reads the environment the worker variable
    // is set in for the spawn.
    let created = unsafe {
        let mut startup = STARTUPINFOEXW::default();
        startup.StartupInfo.cb = std::mem::size_of::<STARTUPINFOEXW>() as u32;
        startup.StartupInfo.dwFlags = STARTF_USESTDHANDLES;
        [startup.StartupInfo.hStdInput, startup.StartupInfo.hStdOutput, startup.StartupInfo.hStdError] = standard;
        startup.lpAttributeList = attributes;
        let ready = InitializeProcThreadAttributeList(attributes, 1, 0, &mut size) != 0;
        let created = ready
            && UpdateProcThreadAttribute(
                attributes,
                0,
                PROC_THREAD_ATTRIBUTE_HANDLE_LIST as usize,
                inherit.as_ptr().cast(),
                inherit.len() * std::mem::size_of::<HANDLE>(),
                std::ptr::null_mut(),
                std::ptr::null(),
            ) != 0
            && SetEnvironmentVariableW(name.as_ptr(), value.as_ptr()) != 0
            && CreateProcessW(
                wide(program.as_os_str()).as_ptr(),
                command.as_mut_ptr(),
                std::ptr::null(),
                std::ptr::null(),
                1,
                EXTENDED_STARTUPINFO_PRESENT,
                std::ptr::null(),
                std::ptr::null(),
                &startup.StartupInfo,
                &mut information,
            ) != 0;
        SetEnvironmentVariableW(name.as_ptr(), std::ptr::null());
        if ready {
            DeleteProcThreadAttributeList(attributes);
        }
        for handle in standard.into_iter().filter(|handle| !handle.is_null()) {
            CloseHandle(handle);
        }
        created
    };
    if !created {
        return None;
    }
    // SAFETY: the new thread's handle is not needed.
    unsafe { CloseHandle(information.hThread) };
    Some(Child::Own { process: information.hProcess, id: information.dwProcessId })
}

/// In the worker, after the outputs are published: release the first
/// process, then hand the standard output and error the caller reads back
/// to it, so a build reading them to their end is not kept waiting.
pub(super) fn notify(pipe: NotifyPipe) -> std::io::Result<()> {
    use std::io::Write as _;
    std::io::stdout().flush()?;
    std::io::stderr().flush()?;
    RELEASED.store(true, Ordering::Release);
    let byte = 1u8;
    let mut written = 0u32;
    let pipe = pipe.0 as HANDLE;
    // SAFETY: the inherited write end, written once and closed.
    let ok = unsafe { WriteFile(pipe, (&raw const byte).cast(), 1, &mut written, std::ptr::null_mut()) };
    let error = (ok == 0 || written != 1).then(std::io::Error::last_os_error);
    // SAFETY: as above.
    unsafe { CloseHandle(pipe) };
    if let Some(error) = error {
        return Err(error);
    }
    let null: Vec<u16> = "NUL\0".encode_utf16().collect();
    // Both before closing either: they are often one console or pipe handle,
    // and a closed value may be reused by the next handle opened.
    let mut old = Vec::new();
    for which in [STD_OUTPUT_HANDLE, STD_ERROR_HANDLE] {
        // SAFETY: standard-handle swaps to a freshly opened NUL device.
        unsafe {
            let previous = GetStdHandle(which);
            let nul = CreateFileW(
                null.as_ptr(),
                GENERIC_WRITE,
                FILE_SHARE_READ | FILE_SHARE_WRITE,
                std::ptr::null(),
                OPEN_EXISTING,
                0,
                std::ptr::null_mut(),
            );
            if nul != INVALID_HANDLE_VALUE && SetStdHandle(which, nul) != 0 {
                old.push(previous as usize);
            }
        }
    }
    old.sort_unstable();
    old.dedup();
    for previous in old {
        let previous = previous as HANDLE;
        if !previous.is_null() && previous != INVALID_HANDLE_VALUE {
            // SAFETY: no longer installed anywhere in this process.
            unsafe { CloseHandle(previous) };
        }
    }
    Ok(())
}

#[test]
fn only_the_inherit_all_payload_lists_caller_handles() {
    let pipe = NotifyPipe(42);
    let parent = std::process::id();
    assert_eq!(pipe.payload(&[]), format!("42:{parent}:"));
    assert_eq!(pipe.payload(&[InheritedCallerHandle(3), InheritedCallerHandle(9)]), format!("42:{parent}:3,9"));
}
