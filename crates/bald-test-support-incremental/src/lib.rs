//! Shared tool invocation and scratch-link checks for incremental integration tests.

use bald_binary_read::endian::{ByteOrder, Le};
pub mod crel;
pub mod lean;
mod loader_memory;
pub mod loader_view;

use std::ffi::OsString;
use std::path::Path;
use std::process::{Command, Stdio};

/// Whether bald patches Mach-O outputs on this host: its driver has that on
/// Unix alone. Elsewhere a changed input means a full link, whose output must
/// pass the same checks.
pub const PATCHES_MACHO: bool = cfg!(unix);

/// Read a link's output without opening it in this process. These tests
/// spawn processes from many threads, and a child holds a copy of every
/// descriptor this process has open until its exec completes, tens of
/// milliseconds under load. An output open there makes the next link's
/// in-place patch decline: its lease check refuses an output another process
/// has open. `cat` opens the output in a process of its own instead.
pub fn read_output(path: impl AsRef<Path>) -> std::io::Result<Vec<u8>> {
    let path = path.as_ref();
    if !cfg!(target_os = "linux") {
        return std::fs::read(path);
    }
    std::fs::metadata(path)?;
    let output = Command::new("cat").arg(path).output()?;
    if !output.status.success() {
        return Err(std::io::Error::other(String::from_utf8_lossy(&output.stderr).into_owned()));
    }
    Ok(output.stdout)
}

/// Overwrite a link's output in place, keeping its inode, without opening it
/// in this process: see [`read_output`].
pub fn write_output(path: impl AsRef<Path>, bytes: impl AsRef<[u8]>) -> std::io::Result<()> {
    use std::io::Write as _;
    let (path, bytes) = (path.as_ref(), bytes.as_ref());
    if !cfg!(target_os = "linux") {
        return std::fs::write(path, bytes);
    }
    let mut tee = Command::new("tee").arg(path).stdin(Stdio::piped()).stdout(Stdio::null()).spawn()?;
    let written = tee.stdin.take().expect("tee's piped input").write_all(bytes);
    let status = tee.wait()?;
    written?;
    if status.success() { Ok(()) } else { Err(std::io::Error::other(format!("tee {}: {status}", path.display()))) }
}

/// Wait until no process has `path` open, after this one had to open it: a
/// child that was being spawned meanwhile keeps a copy until its exec.
pub fn wait_until_closed(path: impl AsRef<Path>) {
    let path = path.as_ref().canonicalize().unwrap();
    let open = || {
        (std::fs::read_dir("/proc").into_iter().flatten().flatten())
            .filter_map(|process| std::fs::read_dir(process.path().join("fd")).ok())
            .flat_map(|descriptors| descriptors.flatten())
            .any(|descriptor| std::fs::read_link(descriptor.path()).is_ok_and(|target| target == path))
    };
    let start = std::time::Instant::now();
    while open() {
        assert!(start.elapsed().as_secs() < 60, "{} stays open", path.display());
        std::thread::sleep(std::time::Duration::from_millis(5));
    }
}

pub fn checked(command: &mut Command) -> String {
    let output = command.env("DEBUGINFOD_URLS", "").output().unwrap();
    assert!(output.status.success(), "{}", String::from_utf8_lossy(&output.stderr));
    String::from_utf8(output.stderr).unwrap()
}

/// Compile one source in the test directory, preserving driver flag order.
pub fn clang_object(dir: &Path, name: &str, extension: &str, source: impl AsRef<[u8]>, flags: &[&str]) {
    let input = format!("{name}.{extension}");
    std::fs::write(dir.join(&input), source).unwrap();
    checked(Command::new("clang").current_dir(dir).args(flags).args(["-c", &input, "-o", &format!("{name}.o")]));
}

pub fn compile(dir: &Path, triple: &str, name: &str, source: &str, c: bool) {
    let flags = ["-target", triple, "-O1", "-ffreestanding", "-fno-stack-protector"];
    clang_object(dir, name, if c { "c" } else { "s" }, source, &flags);
}

/// Run a single worker and report the selected relink path.
pub const SERIAL_STATS: [&str; 3] = ["--no-fork", "--threads=1", "--stats"];
pub const SERIAL_INCREMENTAL: [&str; 4] = ["--no-fork", "--threads=1", "--stats", "--incremental"];
pub const INCREMENTAL_STATS: [&str; 3] = ["--no-fork", "--stats", "--incremental"];

/// A Mach-O library whose SDK and deployment versions agree.
pub fn dylib_args<'a>(arch: &'a str, version: &'a str, install: &'a str) -> [&'a str; 9] {
    ["-dylib", "-arch", arch, "-platform_version", "macos", version, version, "-install_name", install]
}

pub fn link(dir: &Path, args: &[&str], fresh: bool) -> String {
    link_with(dir, &[], args, fresh)
}

fn link_with(dir: &Path, flags: &[&str], args: &[&str], fresh: bool) -> String {
    checked(
        Command::new(bald_test_support_base::bald_executable())
            .current_dir(dir)
            .args(flags)
            .args(args)
            .args(["-o", if fresh { "scratch/out" } else { "out" }])
            .env("BALD_CACHE", cache(dir, fresh)),
    )
}

/// A test linker with fixed flags shared by cached and scratch links.
pub struct Linker<'a, const N: usize> {
    dir: &'a Path,
    flags: [&'a str; N],
}

impl<const N: usize> Linker<'_, N> {
    pub fn link(&self, args: &[&str]) -> String {
        link_with(self.dir, &self.flags, args, false)
    }

    pub fn fresh_equal(&self, args: &[&str]) {
        link_with(self.dir, &self.flags, args, true);
        assert_scratch(self.dir);
    }
}

/// A cached static Mach-O link whose output a fresh link reproduces byte for
/// byte: `-no_uuid` keeps every relink full, as a patch places grown atoms
/// in their sections' reserve. `incremental_macho` covers patches.
pub fn macho_static<'a>(dir: &'a Path, arch: &'a str) -> Linker<'a, 14> {
    Linker {
        dir,
        flags: [
            "--no-fork",
            "--stats",
            "--incremental",
            "-static",
            "-arch",
            arch,
            "-e",
            "_entry",
            "-no_uuid",
            "-no_adhoc_codesign",
            "-platform_version",
            "macos",
            "11",
            "11",
        ],
    }
}

pub fn pe_release(dir: &Path) -> Linker<'_, 8> {
    Linker {
        dir,
        flags: [
            "--no-fork",
            "--stats",
            "/incremental",
            "/release",
            "/timestamp:0",
            "/entry:entry",
            "/subsystem:console",
            "/nodefaultlib",
        ],
    }
}

pub fn wasm_fixed(dir: &Path) -> Linker<'_, 7> {
    Linker {
        dir,
        flags: ["-flavor", "wasm", "--stats", "--incremental", "--no-entry", "--print-gc-sections", "--export=fixed"],
    }
}

/// Relink unchanged inputs, which must take the null-link path; a failure
/// shows Bald's reasons.
pub fn null_link(dir: &Path, args: &[&str]) {
    let log = link(dir, args, false);
    assert!(log.contains("null-link:"), "{args:?} relinked unchanged inputs without a null link:\n{log}");
}

pub fn fresh_equal(dir: &Path, args: &[&str]) {
    link(dir, args, true);
    assert_scratch(dir);
}

#[track_caller]
pub fn linked_output(dir: &Path) -> Vec<u8> {
    read_output(dir.join("out")).unwrap()
}

#[track_caller]
pub fn scratch_output(dir: &Path) -> Vec<u8> {
    read_output(dir.join("scratch/out")).unwrap()
}

#[track_caller]
pub fn assert_scratch(dir: &Path) {
    assert_eq!(linked_output(dir), scratch_output(dir));
}

pub fn relocated(log: &str) -> usize {
    log.lines()
        .filter_map(|l| l.split(" bytes; ").nth(1))
        .filter_map(|v| v.split_whitespace().next()?.parse::<usize>().ok())
        .sum()
}

pub fn fixture() -> tempfile::TempDir {
    let temp = tempfile::tempdir().unwrap();
    std::fs::create_dir(temp.path().join("scratch")).unwrap();
    temp
}

pub fn hits(log: &str, phase: &str) -> usize {
    log.lines()
        .filter_map(|l| l.split(&format!("incremental {phase}: reused ")).nth(1))
        .filter_map(|v| v.split_whitespace().next()?.parse::<usize>().ok())
        .sum()
}

/// Select an isolated warm cache or disable caching for the reference link.
pub fn cache(dir: &Path, fresh: bool) -> OsString {
    if fresh { "0".into() } else { dir.join("cache").into_os_string() }
}

/// Assemble without adding the C compiler options used by `compile`.
pub fn compile_asm(dir: &Path, triple: &str, name: &str, source: &str) {
    clang_object(dir, name, "s", source, &["-target", triple]);
}

/// Assemble a Linux x86-64 fixture without driver optimization flags.
pub fn x86_64_asm(dir: &Path, name: &str, source: &str) {
    compile_asm(dir, "x86_64-linux-gnu", name, source);
}

/// Compile assembly through the same freestanding driver as the C cases.
pub fn x86_64_object(dir: &Path, name: &str, source: &str) {
    compile(dir, "x86_64-linux-gnu", name, source, false);
}

pub fn wasm_c(dir: &Path, name: &str, source: &str) {
    compile(dir, "wasm32", name, source, true);
}

pub fn constant_return_value(mut address: u64, arm: bool, read: impl Fn(u64) -> Vec<u8>) -> u32 {
    for _ in 0..8 {
        let code = read(address);
        if arm {
            let word = Le::get_at::<u32>(&code, 0);
            if word & 0xfc000000 == 0x14000000 {
                address = address.wrapping_add_signed(i64::from((word << 6) as i32 >> 4));
                continue;
            }
            assert_eq!(word & 0xffe0001f, 0x52800000);
            return (word >> 5) & 0xffff;
        }
        if code[0] == 0xe9 {
            address = address.wrapping_add_signed(5 + i64::from(Le::get_at::<i32>(&code, 1)));
            continue;
        }
        assert_eq!(code[0], 0xb8);
        return Le::get_at::<u32>(&code, 1);
    }
    panic!("cyclic entry thunk")
}

pub fn assemble(dir: &Path, triple: &str, name: &str, source: &str) -> std::process::Output {
    std::fs::write(dir.join(format!("{name}.s")), source).unwrap();
    Command::new("clang")
        .args(["-target", triple, "-c"])
        .arg(dir.join(format!("{name}.s")))
        .arg("-o")
        .arg(dir.join(format!("{name}.o")))
        .output()
        .unwrap()
}

pub fn macho_library(
    dir: &Path,
    install: &str,
    arguments: &[&str],
    incremental: bool,
    fresh: bool,
) -> std::process::Output {
    let mut command = Command::new(bald_test_support_base::bald_executable());
    command.current_dir(dir).args([
        "--no-fork",
        "--stats",
        "-dylib",
        "-arch",
        "arm64",
        "-platform_version",
        "macos",
        "11",
        "11",
        "-install_name",
        install,
        "-o",
        if fresh { "fresh/out" } else { "out" },
    ]);
    if incremental {
        command.arg("--incremental");
    }
    command.args(arguments).env("BALD_CACHE", cache(dir, fresh)).output().unwrap()
}

/// `dir` as a process that runs in it names it, after which the default cache
/// of a relative output is named: without the symbolic link in macOS's
/// temporary path. Windows keeps the spelling it was given, and `canonicalize`
/// would change that (`\\?\`, long names for short ones).
pub fn working_directory(dir: &std::path::Path) -> std::path::PathBuf {
    if cfg!(windows) { dir.to_owned() } else { dir.canonicalize().unwrap() }
}
