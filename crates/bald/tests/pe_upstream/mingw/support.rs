use bald_par::{Lazy, Mutex};
use bald_test_support_base::bald_executable;
use bald_test_support_base::elf_tools::available;
use bald_test_support_pe::pe::{P, gcc_bald_command, output_with_timeout, pe_command, run, stderr};
use std::ffi::OsString;
use std::path::{Path, PathBuf};
use std::process::{Command, Output, Stdio};
use std::sync::{Arc, Weak};
use std::time::Duration;

const TARGET_X64: &str = "x86_64-pc-windows-gnu";
const TARGET_X86: &str = "i686-pc-windows-gnu";

static X64: Lazy<Result<Tools, String>> = Lazy::new(|| Tools::find(TARGET_X64, "x86_64"));
static X86: Lazy<Result<Tools, String>> = Lazy::new(|| Tools::find(TARGET_X86, "i686"));

/// The mingw-w64 major version of the CRT these tests come from (the
/// development of 15.0 at 6bbf64ca2c67). Older CRTs lack functions the tests
/// call and behave differently in others.
const MINGW_W64_MAJOR: u32 = 15;

struct Tools {
    rustc: OsString,
    target: &'static str,
    driver: String,
    clang: bool,
    crt_symbols: bald_par::Once<String>,
}

impl Tools {
    fn find(target: &'static str, arch: &str) -> Result<Self, String> {
        let rustc = std::env::var_os("RUSTC").unwrap_or_else(|| "rustc".into());
        let missing_target = || format!("install Rust target {target} and its MinGW-w64 compiler driver");
        let output = Command::new(&rustc)
            .args(["--target", target, "--print", "target-libdir"])
            .output()
            .map_err(|_| missing_target())?;
        let libdir = String::from_utf8_lossy(&output.stdout);
        let core = std::fs::read_dir(libdir.trim()).is_ok_and(|entries| {
            entries.flatten().any(|entry| {
                let name = entry.file_name();
                let name = name.to_string_lossy();
                name.starts_with("libcore-") && name.ends_with(".rlib")
            })
        });
        if !output.status.success() || !core {
            return Err(missing_target());
        }
        let bin = pinned_toolchain_bin();
        let suffix = if bin.is_empty() { "" } else { std::env::consts::EXE_SUFFIX };
        let clang_driver = format!("{bin}{arch}-w64-mingw32-clang{suffix}");
        let gcc_driver = format!("{bin}{arch}-w64-mingw32-gcc{suffix}");
        let clang = available(&clang_driver);
        if !clang && !available(&gcc_driver) {
            assert!(bin.is_empty(), "{bin} holds no {arch} MinGW-w64 compiler driver");
            return Err(missing_target());
        }
        let driver = if clang { clang_driver } else { gcc_driver };
        let major =
            run(Command::new(&driver).args(["-dM", "-E", "-include", "_mingw.h", "-x", "c", "-"]).stdin(Stdio::null()))
                .lines()
                .find_map(|line| line.strip_prefix("#define __MINGW64_VERSION_MAJOR ")?.trim().parse::<u32>().ok())
                .unwrap_or_else(|| panic!("{driver} does not define __MINGW64_VERSION_MAJOR"));
        if major < MINGW_W64_MAJOR {
            assert!(bin.is_empty(), "{driver} has mingw-w64 {major}, not {MINGW_W64_MAJOR}");
            return Err(format!(
                "{driver} has mingw-w64 {major}; these tests need {MINGW_W64_MAJOR}, which scripts/build-mingw-crt.sh installs"
            ));
        }
        Ok(Self { rustc, target, driver, clang, crt_symbols: bald_par::Once::new() })
    }
}

/// LLVM-MinGW with the mingw-w64 CRT these tests come from, which
/// `scripts/build-mingw-crt.sh` installs; older CRTs lack functions the tests
/// call, such as `stat64` and `feenableexcept`. `BALD_TEST_MINGW_BIN` names
/// its `bin` directory, else the script's default install is used when
/// present, else the drivers on `PATH`. Returns the directory with a trailing
/// separator, or an empty prefix for `PATH`.
fn pinned_toolchain_bin() -> String {
    const PINNED: &str = "/opt/bald-test/llvm-mingw-20261202-msvcrt-crt-6bbf64ca2c67/bin";
    let bin = match std::env::var_os("BALD_TEST_MINGW_BIN") {
        Some(bin) => PathBuf::from(bin),
        None if Path::new(PINNED).is_dir() => PathBuf::from(PINNED),
        None => return String::new(),
    };
    assert!(bin.is_dir(), "BALD_TEST_MINGW_BIN={} is not a directory", bin.display());
    format!("{}{}", bin.display(), std::path::MAIN_SEPARATOR)
}

/// The Wine release that runs the images, or `None` on Windows.
fn wine_version() -> Option<(u32, u32)> {
    static VERSION: Lazy<Option<(u32, u32)>> = Lazy::new(|| {
        if cfg!(windows) {
            return None;
        }
        // "wine-9.0 (Ubuntu 9.0~repack-4build3)" or "wine-11.20".
        let output = Command::new("wine").arg("--version").output().ok()?;
        let text = String::from_utf8_lossy(&output.stdout);
        let version = text.trim().strip_prefix("wine-")?.split([' ', '-']).next()?;
        let (major, minor) = version.split_once('.')?;
        Some((major.parse().ok()?, minor.split('.').next()?.parse().ok()?))
    });
    *VERSION
}

pub struct Fixture {
    pub dir: P,
    tools: &'static Tools,
    wine_prefix: Arc<WinePrefix>,
}

impl Fixture {
    pub fn new() -> Option<Self> {
        Self::from_tools(X64.as_ref())
    }

    pub fn new_i686() -> Option<Self> {
        Self::from_tools(X86.as_ref())
    }

    fn from_tools(tools: Result<&'static Tools, &String>) -> Option<Self> {
        let tools = tools.inspect_err(|reason| eprintln!("skipping: {reason}")).ok()?;
        Some(Self { dir: P::new(), tools, wine_prefix: wine_prefix() })
    }

    pub fn clang(&self) -> bool {
        self.tools.clang
    }

    pub fn tool_file(&self, name: &str) -> String {
        let path = run(Command::new(&self.tools.driver).arg(format!("-print-file-name={name}")));
        let path = path.trim();
        assert!(Path::new(path).is_file(), "{} did not find {name}", self.tools.driver);
        path.to_owned()
    }

    pub fn ucrt(&self) -> bool {
        run(Command::new(&self.tools.driver)
            .args(["-dM", "-E", "-include", "_mingw.h", "-x", "c", "-"])
            .stdin(Stdio::null()))
        .lines()
        .any(|line| line.starts_with("#define _UCRT "))
    }

    pub fn has_crt_symbol(&self, symbol: &str) -> bool {
        let driver = &self.tools.driver;
        let symbols = self.tools.crt_symbols.get_or_init(|| {
            let archive = run(Command::new(driver).arg("-print-file-name=libmingw32.a"));
            run(Command::new("llvm-nm").args(["--defined-only", "--just-symbol-name", archive.trim()]))
        });
        if symbols.lines().any(|line| line == symbol) {
            return true;
        }
        eprintln!("skipping: {driver}'s MinGW CRT does not define {symbol}");
        false
    }

    pub fn compile(&self, name: &str, source: &str, config: &[&str]) -> String {
        let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/pe_upstream/mingw/fixtures").join(source);
        let mut command = Command::new(&self.tools.rustc);
        command
            .args([
                "--target",
                self.tools.target,
                "--edition=2024",
                "--crate-type=lib",
                "--emit=obj",
                "-Cpanic=abort",
                "-O",
            ])
            .arg("--crate-name")
            .arg(name)
            .arg(path);
        for flag in config {
            command.args(["--cfg", flag]);
        }
        let object = format!("{name}.o");
        run(command.arg("-o").arg(self.dir.path(&object)));
        object
    }

    pub fn link(&self, image: &str, args: &[&str]) -> PathBuf {
        self.link_with(&self.tools.driver, image, args)
    }

    pub fn native_exe(&self, name: &str, source: &str) -> Option<PathBuf> {
        let cpp = source.ends_with(".cpp");
        let driver = if cpp {
            let compiler = if self.clang() { "clang++" } else { "g++" };
            let (prefix, name) = self.tools.driver.rsplit_once('-').unwrap();
            let suffix = name.strip_prefix(if self.clang() { "clang" } else { "gcc" }).unwrap();
            format!("{prefix}-{compiler}{suffix}")
        } else {
            self.tools.driver.clone()
        };
        if !available(&driver) {
            eprintln!("skipping: {name}: install {driver}");
            return None;
        }
        let dir = self.dir.dir.path();
        let fixtures = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/pe_upstream/mingw/fixtures/native");
        run(Command::new(&driver)
            .current_dir(dir)
            .args(["-O1", "-c"])
            .arg(fixtures.join(source))
            .args(["-o", "input.o"]));
        run(Command::new(&self.tools.driver)
            .current_dir(dir)
            .args(["-O1", "-c"])
            .arg(fixtures.join("libtest.c"))
            .args(["-o", "libtest.o"]));
        self.dir.llvm_ar("libtest.a", &[&self.dir.path("libtest.o")]);
        let mut args = vec!["input.o", "libtest.a"];
        if cpp {
            args.push("-static");
        }
        Some(self.link_with(&driver, &format!("{name}.exe"), &args))
    }

    fn link_with(&self, compiler: &str, image: &str, args: &[&str]) -> PathBuf {
        let mut argv = vec!["-o", image];
        argv.extend_from_slice(args);
        let dir = self.dir.dir.path();
        let mut command = if self.clang() {
            let mut command = Command::new(compiler);
            command.current_dir(dir).arg(format!("-fuse-ld={}", bald_executable().display())).args(argv);
            command
        } else {
            gcc_bald_command(compiler, dir, &argv)
        };
        run(&mut command);
        self.dir.path(image)
    }

    pub fn exe(&self, name: &str, source: &str, config: &[&str], flags: &[&str]) -> PathBuf {
        let obj = self.compile(name, source, config);
        let mut args = vec![obj.as_str()];
        args.extend_from_slice(flags);
        self.link(&format!("{name}.exe"), &args)
    }

    pub fn execute(&self, image: &Path, args: &[&str]) -> Option<Output> {
        let Some(mut command) = pe_command(image) else {
            eprintln!("skipping: execution of {}: install Wine or run on Windows", image.display());
            return None;
        };
        if self.tools.target == TARGET_X86 && !cfg!(windows) && !self.wine_runs_pe32() {
            eprintln!(
                "skipping: PE32 execution of {}: this Wine runner could not launch a PE32 probe",
                image.display()
            );
            return None;
        }
        let (out, timed_out) = output_with_timeout(
            command.current_dir(self.dir.dir.path()).env("WINEPREFIX", &self.wine_prefix.path).args(args),
            Duration::from_secs(90),
        );
        assert!(!timed_out, "{} timed out: {}", image.display(), stderr(&out));
        Some(out)
    }

    fn wine_runs_pe32(&self) -> bool {
        static RUNS: bald_par::Once<bool> = bald_par::Once::new();
        *RUNS.get_or_init(|| {
            // Use the compiler driver's reference linker to probe the runner
            // independently of any Bald-produced images.
            let obj = self.compile("probe_pe32", "startup.rs", &["check_argv"]);
            run(Command::new(&self.tools.driver).current_dir(self.dir.dir.path()).args([&obj, "-o", "probe_pe32.exe"]));
            let image = self.dir.path("probe_pe32.exe");
            let Some(mut command) = pe_command(&image) else { return false };
            let (out, timed_out) = output_with_timeout(
                command.current_dir(self.dir.dir.path()).env("WINEPREFIX", &self.wine_prefix.path),
                Duration::from_secs(30),
            );
            !timed_out && out.status.success()
        })
    }

    /// Whether the Wine running the images predates `release`, the first
    /// with the runtime `feature` a test needs; says so to skip its run.
    pub fn wine_predates(&self, release: (u32, u32), feature: &str) -> bool {
        let Some(version) = wine_version() else { return false };
        if version >= release {
            return false;
        }
        let (major, minor) = version;
        eprintln!("skipping: execution: Wine {major}.{minor} lacks {feature} (Wine {}.{})", release.0, release.1);
        true
    }

    pub fn expect(&self, image: &Path, args: &[&str], status: i32, stdout: &str) {
        if let Some(out) = self.execute(image, args) {
            assert_eq!(out.status.code(), Some(status), "{}: {out:?}", image.display());
            assert_eq!(String::from_utf8_lossy(&out.stdout).replace("\r\n", "\n"), stdout, "{}", image.display());
        }
    }
}

/// A Wine prefix: this process's own, or one a nextest slot keeps.
pub struct WinePrefix {
    path: PathBuf,
    _owned: Option<P>,
    _lock: Option<std::fs::File>,
}

/// Booting a prefix takes seconds and writes 1.3 GB of DLLs. Under nextest
/// (one process per test) each slot of the `wine` test group keeps one prefix
/// in Cargo's target temporary directory, and later tests and runs reuse it:
/// one test at a time holds a slot's lock, so as under `cargo test` no two
/// fixtures share a directory. A slot another run holds falls back to a
/// prefix of this process's own. Each fixture runs from its own directory so
/// the loader only finds that fixture's DLLs.
fn wine_prefix() -> Arc<WinePrefix> {
    static PREFIX: Mutex<Weak<WinePrefix>> = Mutex::new(Weak::new());
    PREFIX.with(|prefix| {
        if let Some(current) = prefix.upgrade() {
            return current;
        }
        let current = Arc::new(nextest_slot_prefix().unwrap_or_else(|| {
            let owned = P::new();
            WinePrefix { path: owned.dir.path().to_path_buf(), _owned: Some(owned), _lock: None }
        }));
        *prefix = Arc::downgrade(&current);
        current
    })
}

fn nextest_slot_prefix() -> Option<WinePrefix> {
    std::env::var_os("NEXTEST_RUN_ID")?;
    let slot = std::env::var("NEXTEST_TEST_GROUP_SLOT").ok().filter(|slot| slot != "none")?;
    let root = Path::new(env!("CARGO_TARGET_TMPDIR")).join("bald-wine");
    std::fs::create_dir_all(&root).ok()?;
    let lock = std::fs::File::create(root.join(format!("slot-{slot}.lock"))).ok()?;
    lock.try_lock().ok()?;
    let path = root.join(format!("slot-{slot}"));
    std::fs::create_dir_all(&path).ok()?;
    Some(WinePrefix { path, _owned: None, _lock: Some(lock) })
}
