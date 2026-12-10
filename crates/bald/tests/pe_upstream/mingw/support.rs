use bald_test_support_base::bald_executable;
use bald_test_support_base::elf_tools::available;
use bald_test_support_pe::pe::{P, gcc_bald_command, output_with_timeout, pe_command, run, stderr};
use std::ffi::OsString;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::sync::{Arc, LazyLock, Mutex, Weak};
use std::time::Duration;

pub const TARGET: &str = "x86_64-pc-windows-gnu";
pub const CLANG: &str = "x86_64-w64-mingw32-clang";
const GCC: &str = "x86_64-w64-mingw32-gcc";

static TOOLS: LazyLock<Option<Tools>> = LazyLock::new(|| {
    let rustc = std::env::var_os("RUSTC").unwrap_or_else(|| "rustc".into());
    let output = Command::new(&rustc).args(["--target", TARGET, "--print", "target-libdir"]).output().ok()?;
    let libdir = String::from_utf8_lossy(&output.stdout);
    let core = std::fs::read_dir(libdir.trim()).ok()?.flatten().any(|entry| {
        let name = entry.file_name();
        let name = name.to_string_lossy();
        name.starts_with("libcore-") && name.ends_with(".rlib")
    });
    if !output.status.success() || !core {
        return None;
    }
    let clang = available(CLANG);
    (clang || available(GCC)).then_some(Tools { rustc, clang })
});

struct Tools {
    rustc: OsString,
    clang: bool,
}

pub struct Fixture {
    pub dir: P,
    tools: &'static Tools,
    wine_prefix: Arc<P>,
}

impl Fixture {
    pub fn new() -> Option<Self> {
        let Some(tools) = TOOLS.as_ref() else {
            eprintln!("skipping: install Rust target {TARGET} and an x64 MinGW-w64 compiler driver");
            return None;
        };
        Some(Self { dir: P::new(), tools, wine_prefix: wine_prefix() })
    }

    pub fn clang(&self) -> bool {
        self.tools.clang
    }

    pub fn has_crt_symbol(&self, symbol: &str) -> bool {
        let driver = if self.clang() { CLANG } else { GCC };
        let archive = run(Command::new(driver).arg("-print-file-name=libmingw32.a"));
        let symbols = run(Command::new("llvm-nm").args(["--defined-only", "--just-symbol-name", archive.trim()]));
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
            .args(["--target", TARGET, "--edition=2024", "--crate-type=lib", "--emit=obj", "-Cpanic=abort", "-O"])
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
        let mut argv = vec!["-o", image];
        argv.extend_from_slice(args);
        let dir = self.dir.dir.path();
        let mut command = if self.clang() {
            let mut command = Command::new(CLANG);
            command.current_dir(dir).arg(format!("-fuse-ld={}", bald_executable().display())).args(argv);
            command
        } else {
            gcc_bald_command(GCC, dir, &argv)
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
            eprintln!("skipping execution of {}: install Wine or run on Windows", image.display());
            return None;
        };
        let (out, timed_out) = output_with_timeout(
            command.current_dir(self.dir.dir.path()).env("WINEPREFIX", self.wine_prefix.dir.path()).args(args),
            Duration::from_secs(90),
        );
        assert!(!timed_out, "{} timed out: {}", image.display(), stderr(&out));
        Some(out)
    }

    pub fn expect(&self, image: &Path, args: &[&str], status: i32, stdout: &str) {
        if let Some(out) = self.execute(image, args) {
            assert_eq!(out.status.code(), Some(status), "{}: {out:?}", image.display());
            assert_eq!(String::from_utf8_lossy(&out.stdout).replace("\r\n", "\n"), stdout, "{}", image.display());
        }
    }
}

/// Use one isolated prefix per test process. Each fixture runs from its own
/// directory so the loader only finds that fixture's DLLs.
fn wine_prefix() -> Arc<P> {
    static PREFIX: Mutex<Weak<P>> = Mutex::new(Weak::new());
    let mut prefix = PREFIX.lock().unwrap();
    if let Some(current) = prefix.upgrade() {
        return current;
    }
    let current = Arc::new(P::new());
    *prefix = Arc::downgrade(&current);
    current
}
