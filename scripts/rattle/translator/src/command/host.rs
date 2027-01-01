//! Byte-preserving adapter for Rattle's Rust FFI on Linux.
use std::{
    ffi::OsStr,
    io,
    os::unix::{
        ffi::OsStrExt,
        process::{CommandExt, ExitStatusExt},
    },
    process::{Command, ExitStatus},
};

pub type Completed = io::Result<ExitStatus>;
pub type Spawned = io::Result<std::process::Child>;
pub type Killed = io::Result<()>;

pub fn spawned(result: &Spawned) -> bool {
    result.is_ok()
}

pub fn take_child(result: Spawned) -> std::process::Child {
    result.unwrap()
}

pub fn spawn_error(result: Spawned) -> io::Error {
    result.unwrap_err()
}

pub fn killed(result: &Killed) -> bool {
    result.is_ok()
}

pub fn kill_error(result: Killed) -> io::Error {
    result.unwrap_err()
}

pub fn new(program: &[u8]) -> Command {
    Command::new(OsStr::from_bytes(program))
}

pub fn arg(command: &mut Command, value: &[u8]) {
    command.arg(OsStr::from_bytes(value));
}

pub fn arg0(command: &mut Command, value: &[u8]) {
    command.arg0(OsStr::from_bytes(value));
}

pub fn exec(command: &mut Command) -> io::Error {
    command.exec()
}

pub fn env(command: &mut Command, key: &[u8], value: &[u8]) {
    command.env(OsStr::from_bytes(key), OsStr::from_bytes(value));
}

pub fn env_remove(command: &mut Command, key: &[u8]) {
    command.env_remove(OsStr::from_bytes(key));
}

pub fn run(command: &mut Command) -> Completed {
    command.status()
}

pub fn is_ok(result: &Completed) -> bool {
    result.is_ok()
}

pub fn take_status(result: Completed) -> i32 {
    result.expect("only called for Ok").into_raw()
}

pub fn take_error(result: Completed) -> io::Error {
    result.expect_err("only called for Err")
}

pub type Capture = io::Result<std::process::Output>;
pub type Buffer = Vec<u8>;

pub fn current_dir(command: &mut Command, value: &[u8]) {
    command.current_dir(OsStr::from_bytes(value));
}

pub fn capture(command: &mut Command) -> Capture {
    command.output()
}

pub fn captured(result: &Capture) -> bool {
    result.is_ok()
}

pub fn stdout(result: &mut Capture) -> Buffer {
    std::mem::take(&mut result.as_mut().expect("only called for Ok").stdout)
}

pub fn stderr(result: &mut Capture) -> Buffer {
    std::mem::take(&mut result.as_mut().expect("only called for Ok").stderr)
}

pub fn child_status(result: Capture) -> i32 {
    result.expect("only called for Ok").status.into_raw()
}

pub fn capture_error(result: Capture) -> io::Error {
    result.expect_err("only called for Err")
}

pub fn bytes(buffer: &Buffer) -> &[u8] {
    buffer
}

pub fn debug_error(error: &io::Error) -> Buffer {
    format!("{error:?}").into_bytes()
}

pub fn program(command: &Command) -> &[u8] {
    command.get_program().as_bytes()
}

pub fn copy_args(command: &mut Command, source: &Command) {
    command.args(source.get_args());
}

/// # Safety
/// The caller transfers sole ownership of a live descriptor in 0..=i32::MAX.
pub unsafe fn stream_from_fd(descriptor: u32) -> std::process::Stdio {
    use std::os::fd::{FromRawFd, OwnedFd};
    // SAFETY: the Rattle caller just consumed the file or descriptor.
    std::process::Stdio::from(unsafe { OwnedFd::from_raw_fd(descriptor.cast_signed()) })
}

pub fn stdin(command: &mut Command, stream: std::process::Stdio) {
    command.stdin(stream);
}
pub fn stdout_to(command: &mut Command, stream: std::process::Stdio) {
    command.stdout(stream);
}
pub fn stderr_to(command: &mut Command, stream: std::process::Stdio) {
    command.stderr(stream);
}

pub fn display_error(error: &io::Error) -> Buffer {
    error.to_string().into_bytes()
}

pub fn os_code(error: &io::Error, code: &mut i32) -> bool {
    if let Some(n) = error.raw_os_error() {
        *code = n;
        true
    } else {
        false
    }
}

// Pass names of shared standard variants. A non_exhaustive Rust enum
// has no stable discriminants. Numeric OS errors take the separate path.
pub fn kind_name(error: &io::Error) -> &'static str {
    macro_rules! kinds {
        ($($kind:ident),+ $(,)?) => {
            match error.kind() {
                $(io::ErrorKind::$kind => stringify!($kind),)+
                _ => "Uncategorized",
            }
        }
    }
    kinds! {
        NotFound,
        PermissionDenied,
        ConnectionRefused,
        ConnectionReset,
        HostUnreachable,
        NetworkUnreachable,
        ConnectionAborted,
        NotConnected,
        AddrInUse,
        AddrNotAvailable,
        NetworkDown,
        BrokenPipe,
        AlreadyExists,
        WouldBlock,
        NotADirectory,
        IsADirectory,
        DirectoryNotEmpty,
        ReadOnlyFilesystem,
        StaleNetworkFileHandle,
        InvalidInput,
        InvalidData,
        TimedOut,
        WriteZero,
        StorageFull,
        NotSeekable,
        QuotaExceeded,
        FileTooLarge,
        ResourceBusy,
        ExecutableFileBusy,
        Deadlock,
        CrossesDevices,
        TooManyLinks,
        InvalidFilename,
        ArgumentListTooLong,
        Interrupted,
        Unsupported,
        UnexpectedEof,
        OutOfMemory,
        Other,
    }
}

// Ask the host about its own wait status. In particular, termination
// by signal has no exit code, even when the signal number fits in u8.
pub fn success(raw: i32) -> bool {
    ExitStatus::from_raw(raw).success()
}

fn read_number(number: Option<i32>, value: &mut i32) -> bool {
    if let Some(n) = number {
        *value = n;
        true
    } else {
        false
    }
}

pub fn exit_code(raw: i32, value: &mut i32) -> bool {
    read_number(ExitStatus::from_raw(raw).code(), value)
}

pub fn signal(raw: i32, value: &mut i32) -> bool {
    read_number(ExitStatus::from_raw(raw).signal(), value)
}

pub fn stopped_signal(raw: i32, value: &mut i32) -> bool {
    read_number(ExitStatus::from_raw(raw).stopped_signal(), value)
}

pub fn core_dumped(raw: i32) -> bool {
    ExitStatus::from_raw(raw).core_dumped()
}

pub fn continued(raw: i32) -> bool {
    ExitStatus::from_raw(raw).continued()
}

pub fn display_status(raw: i32) -> Buffer {
    ExitStatus::from_raw(raw).to_string().into_bytes()
}

// Preserve the allocation and validate the byte buffer once in its owner.
pub type Text = String;
pub type InvalidText = std::string::FromUtf8Error;
pub type Decoded = Result<Text, InvalidText>;

pub fn decode(bytes: Buffer) -> Decoded {
    String::from_utf8(bytes)
}

pub fn valid(value: &Decoded) -> bool {
    value.is_ok()
}

pub fn into_text(value: Decoded) -> Text {
    value.expect("only called for Ok")
}

pub fn into_invalid(value: Decoded) -> InvalidText {
    value.expect_err("only called for Err")
}

pub fn as_str(text: &Text) -> &str {
    text.as_str()
}

pub fn debug_invalid(error: &InvalidText) -> Buffer {
    format!("{error:?}").into_bytes()
}

// A Linux sched_setaffinity hook must run entirely in the Rust host
// between fork and exec. Borrow the capture already owned by Command.
// Preserve the errno lookup on error, even when the result is discarded.
mod affinity {
    pub type Words = [u64; 16];

    unsafe extern "C" {
        fn sched_setaffinity(pid: i32, len: usize, set: *const Words) -> i32;
        fn __errno_location() -> *mut i32;
    }

    #[inline(always)]
    pub fn apply(words: &Words) {
        // SAFETY: the kernel reads exactly the specified number of bytes.
        if unsafe { sched_setaffinity(0, std::mem::size_of::<Words>(), words) } == -1 {
            // SAFETY: this obtains the calling thread's errno location.
            let _ = unsafe { __errno_location() };
        }
    }
}

pub fn install_affinity(command: &mut Command, words: &[u64]) {
    let words: affinity::Words = words.try_into().expect("x86-64 Linux CPU set");
    // SAFETY: the callback borrows only the owned mask and calls the
    // native affinity primitive and errno accessor. It always returns Ok.
    unsafe {
        command.pre_exec(move || {
            affinity::apply(&words);
            Ok(())
        });
    }
}
