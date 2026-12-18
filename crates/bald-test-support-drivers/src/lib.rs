use bald_test_support_base::bald_as;
use bald_test_support_base::elf_core::TestDir;
use std::ffi::OsStr;
use std::io::{Read, Seek};
#[cfg(unix)]
use std::os::unix::process::CommandExt as _;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::time::{Duration, Instant};

pub mod gcc;
pub mod glibc;

/// The positive ID of an unreaped child, suitable for kill or killpg.
/// Zero and negative IDs have special meanings for Unix signals.
#[cfg(unix)]
pub fn child_pid(child: &std::process::Child) -> nix::unistd::Pid {
    let pid = i32::try_from(child.id()).expect("child PID fits pid_t");
    assert!(pid > 0);
    nix::unistd::Pid::from_raw(pid)
}

/// Apply equal hard and soft limits to a fixture and its descendants.
#[cfg(target_os = "linux")]
pub fn child_limits(
    command: &mut Command,
    limits: &'static [(nix::sys::resource::Resource, nix::sys::resource::rlim_t)],
) {
    // SAFETY: the child only reads a static array and calls setrlimit.
    // Converting errno to a raw OS error does not allocate.
    unsafe {
        command.pre_exec(move || {
            for &(resource, value) in limits {
                nix::sys::resource::setrlimit(resource, value, value)?;
            }
            Ok(())
        });
    }
}

/// Run test tools that must succeed, preserving their diagnostics at the call site.
pub trait CheckedCommand {
    /// Select the output of a compiler, assembler or linker.
    fn output_file(&mut self, path: impl AsRef<OsStr>) -> &mut Command;

    /// Append a single input and its output path in compiler argument order.
    fn input_output(&mut self, input: impl AsRef<OsStr>, output: impl AsRef<OsStr>) -> &mut Command;

    #[track_caller]
    fn checked_as(&mut self, what: &str) -> Output;

    #[track_caller]
    fn checked_output(&mut self) -> Output {
        self.checked_as("command")
    }

    #[track_caller]
    fn checked_stdout(&mut self) -> String {
        String::from_utf8_lossy(&self.checked_output().stdout).into_owned()
    }
}

impl CheckedCommand for Command {
    fn output_file(&mut self, path: impl AsRef<OsStr>) -> &mut Command {
        self.arg("-o").arg(path)
    }

    fn input_output(&mut self, input: impl AsRef<OsStr>, output: impl AsRef<OsStr>) -> &mut Command {
        self.arg(input).output_file(output)
    }

    fn checked_as(&mut self, what: &str) -> Output {
        bald_test_support_base::elf_core::output_ok(self, what)
    }
}

/// Run a tool in a fixture directory so its relative arguments resolve there.
pub fn command_in(program: impl AsRef<OsStr>, dir: impl AsRef<Path>) -> Command {
    let mut command = Command::new(program);
    command.current_dir(dir);
    command
}

/// Run the linker or a compiler driver without consulting the Bald cache.
pub fn uncached(program: impl AsRef<OsStr>) -> Command {
    let mut command = Command::new(program);
    command.env("BALD_CACHE", "0");
    command
}

pub fn uncached_in(program: impl AsRef<OsStr>, dir: impl AsRef<Path>) -> Command {
    let mut command = uncached(program);
    command.current_dir(dir);
    command
}

/// Use a particular LLD or Bald's ld.lld with clang, without a link cache.
pub fn clang_lld(dir: &Path, linker: &Path) -> Command {
    let mut clang = uncached_in("clang", dir);
    clang.arg("-fuse-ld=lld").arg(format!("--ld-path={}", linker.display()));
    clang
}

/// Link against libraries in the program's own directory. On success, leave
/// execution to the caller so tests can check different runtime outcomes.
pub fn link_with_origin(
    dir: &Path,
    linker: &Path,
    flags: &[&str],
    inputs: &[&str],
    out: &str,
) -> Result<Command, String> {
    let linked = clang_lld(dir, linker)
        .args(flags)
        .args(inputs)
        .args(["-Wl,-rpath,$ORIGIN", "-o", out])
        .output()
        .expect("spawn clang");
    if !linked.status.success() {
        return Err(String::from_utf8_lossy(&linked.stderr).into_owned());
    }
    Ok(Command::new(dir.join(out)))
}

/// Assemble a fixture using full paths, without changing the working directory.
#[track_caller]
pub fn llvm_mc_file(dir: &Path, triple: &str, flags: &[&str], name: &str, source: impl AsRef<[u8]>) -> PathBuf {
    let src = write_fixture(dir.join(format!("{name}.s")), source);
    let obj = dir.join(format!("{name}.o"));
    Command::new("llvm-mc")
        .args(["-filetype=obj", "-triple", triple])
        .args(flags)
        .input_output(src, &obj)
        .checked_output();
    obj
}

/// Use relative file names in suites that run the linker in the fixture directory.
#[track_caller]
pub fn llvm_mc_relative(dir: &Path, triple: &str, flags: &[&str], name: &str, source: &str) -> String {
    let src = format!("{name}.s");
    write_fixture(dir.join(&src), source);
    let obj = format!("{name}.o");
    command_in("llvm-mc", dir)
        .args(["-filetype=obj", "-triple", triple])
        .args(flags)
        .input_output(src, &obj)
        .checked_output();
    obj
}

/// Temporary directory for suites that only need a path. Keeping its owner
/// with the path avoids cloning a PathBuf or passing both through fixtures.
pub struct ScratchDir(tempfile::TempDir);

pub fn scratch_dir() -> ScratchDir {
    ScratchDir(tempfile::tempdir().expect("create test directory"))
}

impl std::ops::Deref for ScratchDir {
    type Target = Path;

    fn deref(&self) -> &Path {
        self.0.path()
    }
}

impl AsRef<Path> for ScratchDir {
    fn as_ref(&self) -> &Path {
        self
    }
}

impl AsRef<OsStr> for ScratchDir {
    fn as_ref(&self) -> &OsStr {
        self.as_os_str()
    }
}

impl ScratchDir {
    pub fn with_tools(tools: &[&str]) -> Option<Self> {
        TestDir::with_tools(tools).map(|test| Self(test.dir))
    }

    pub fn with_tools_quiet(tools: &[&str]) -> Option<Self> {
        TestDir::with_tools_quiet(tools).map(|test| Self(test.dir))
    }

    pub fn write(&self, name: &str, contents: impl AsRef<[u8]>) -> PathBuf {
        write_fixture(self.join(name), contents)
    }
}

/// Write a test input and keep its path for later tool invocations.
#[track_caller]
pub fn write_fixture(path: PathBuf, contents: impl AsRef<[u8]>) -> PathBuf {
    std::fs::write(&path, contents).unwrap_or_else(|error| panic!("cannot write {}: {error}", path.display()));
    path
}

pub fn bald(dir: &Path, driver: &str, args: &[&str]) -> Output {
    Command::new(bald_as(dir, if driver == "ld" { "ld.bfd" } else { driver }))
        .env("BALD_CACHE", "0")
        .current_dir(dir)
        .args(args)
        .output()
        .expect("run bald")
}

pub fn bald_bin(dir: &Path, names: &[&str]) -> PathBuf {
    let bin = dir.join("bin");
    std::fs::create_dir_all(&bin).unwrap();
    for name in names {
        bald_as(&bin, name);
    }
    bin
}

pub fn bald_link(t: &TestDir, name: &str) -> PathBuf {
    let dir = t.path("bald-bin");
    std::fs::create_dir_all(&dir).unwrap();
    bald_as(&dir, name)
}

pub fn driver_dir(t: &TestDir, names: &[&str]) -> PathBuf {
    let dir = t.path("bald-bin");
    if !dir.exists() {
        std::fs::create_dir(&dir).unwrap();
        for name in names {
            bald_as(&dir, name);
        }
    }
    dir
}

/// The driver used by ELF comparisons against GNU ld and LLVM.
pub fn elf_flavor(name: &str) -> &'static str {
    match name {
        "gnu" | "ld" | "ld.bfd" => "ld.bfd",
        "lld" | "ld.lld" => "ld.lld",
        _ => panic!("unknown ELF driver {name}"),
    }
}

/// Wait for `child`, killing it after `timeout`.
pub fn wait_child(child: &mut std::process::Child, timeout: std::time::Duration) -> Option<std::process::ExitStatus> {
    let deadline = std::time::Instant::now() + timeout;
    loop {
        if let Some(status) = child.try_wait().unwrap() {
            return Some(status);
        }
        if std::time::Instant::now() > deadline {
            let _ = child.kill();
            let _ = child.wait();
            return None;
        }
        std::thread::sleep(std::time::Duration::from_millis(20));
    }
}

/// Captured process execution with a portable deadline. The polling is test
/// harness only; production linker timing is unaffected.
pub fn output_with_timeout(command: &mut Command, timeout: Duration) -> (Output, bool) {
    // A full pipe can stall a verbose tool, and a surviving descendant can keep a pipe open.
    let stdout = tempfile::tempfile().unwrap();
    let stderr = tempfile::tempfile().unwrap();
    command.stdout(stdout.try_clone().unwrap()).stderr(stderr.try_clone().unwrap());
    #[cfg(unix)]
    command.process_group(0);
    // Another test can fork while we are copying a tool and hold its write
    // handle until exec. Retry only a refused spawn, within the same deadline.
    let start = Instant::now();
    let grace = timeout.min(Duration::from_secs(1));
    let mut child = loop {
        match command.spawn() {
            Err(error) if error.kind() == std::io::ErrorKind::ExecutableFileBusy && start.elapsed() < grace => {
                std::thread::sleep(Duration::from_millis(10).min(grace.saturating_sub(start.elapsed())));
            }
            result => break result.unwrap_or_else(|error| panic!("cannot start {command:?}: {error}")),
        }
    };
    let (status, timed_out) = loop {
        if let Some(status) = child.try_wait().unwrap() {
            break (status, false);
        }
        if start.elapsed() >= timeout {
            #[cfg(unix)]
            {
                use nix::sys::signal::{Signal, killpg};
                // process_group(0) made the unreaped child's PID its process group ID.
                let _ = killpg(child_pid(&child), Signal::SIGKILL);
            }
            let _ = child.kill();
            break (child.wait().unwrap(), true);
        }
        std::thread::sleep(Duration::from_millis(10));
    };
    let read = |mut file: std::fs::File| {
        file.rewind().unwrap();
        let mut bytes = Vec::new();
        let length = file.metadata().unwrap().len();
        file.take(length).read_to_end(&mut bytes).unwrap();
        bytes
    };
    (Output { status, stdout: read(stdout), stderr: read(stderr) }, timed_out)
}

#[cfg(all(test, unix))]
mod timeout_tests {
    use super::output_with_timeout;
    use std::io::Read as _;
    use std::os::fd::OwnedFd;
    use std::os::unix::net::UnixStream;
    use std::process::Command;
    use std::time::Duration;

    #[test]
    #[cfg(target_os = "linux")]
    fn resource_limits_only_apply_to_the_spawned_tool() {
        use nix::sys::resource::{Resource, getrlimit};
        let before = getrlimit(Resource::RLIMIT_NOFILE).unwrap();
        let mut command = Command::new("/bin/sh");
        command.args(["-c", "ulimit -Sn && ulimit -Hn && ulimit -c"]);
        super::child_limits(&mut command, &[(Resource::RLIMIT_NOFILE, 20), (Resource::RLIMIT_CORE, 0)]);
        let output = command.output().unwrap();
        assert!(output.status.success());
        assert_eq!(output.stdout, b"20\n20\n0\n");
        assert_eq!(getrlimit(Resource::RLIMIT_NOFILE).unwrap(), before);
    }

    #[test]
    #[cfg(target_os = "linux")]
    fn starts_a_copied_tool_after_its_writer_closes() {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("echo");
        std::fs::copy("/bin/echo", &path).unwrap();
        let writer = std::fs::OpenOptions::new().write(true).open(&path).unwrap();
        let mut command = Command::new(path);
        command.arg("ready");
        assert_eq!(command.spawn().unwrap_err().kind(), std::io::ErrorKind::ExecutableFileBusy);
        let closer = std::thread::spawn(move || {
            std::thread::sleep(Duration::from_millis(50));
            drop(writer);
        });
        let (output, timed_out) = output_with_timeout(&mut command, Duration::from_secs(5));
        closer.join().unwrap();
        assert!(!timed_out && output.status.success());
        assert_eq!(output.stdout, b"ready\n");
    }

    #[test]
    fn captures_output_larger_than_a_pipe() {
        let mut command = Command::new("dd");
        command.args(["if=/dev/zero", "bs=1024", "count=256"]);
        let (output, timed_out) = output_with_timeout(&mut command, Duration::from_secs(10));
        assert!(!timed_out && output.status.success());
        assert_eq!(output.stdout.len(), 256 * 1024);
    }

    #[test]
    fn times_out_a_tool_and_its_child() {
        let (mut socket, child_socket) = UnixStream::pair().unwrap();
        socket.set_read_timeout(Some(Duration::from_secs(2))).unwrap();
        let mut command = Command::new("sh");
        command.stdin(OwnedFd::from(child_socket));
        command.args(["-c", "exec 3<&0; (sleep 5; echo survived >&3) & echo waiting >&2; wait"]);
        let (output, timed_out) = output_with_timeout(&mut command, Duration::from_secs(1));
        drop(command);
        assert!(timed_out && !output.status.success());
        assert_eq!(output.stderr, b"waiting\n");
        assert_eq!(socket.read(&mut [0]).unwrap(), 0, "the grandchild survived its deadline");
    }
}
