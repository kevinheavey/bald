use std::ffi::{OsStr, OsString};
use std::fs;
use std::os::unix::fs::symlink;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::time::Duration;

use bald_test_support_drivers::output_with_timeout;

use super::{checked, directory, required_path, workspace};

mod applications;
mod dylink;
mod measurement;
mod runtime;
mod sqlite;
mod startup;
mod tls;

use measurement::{Measurement, positive};

const MEMORY64: &str = "-sMEMORY64=1";

#[derive(Clone, Copy)]
enum Width {
    Wasm32,
    Wasm64,
}

impl Width {
    const ALL: [Self; 2] = [Self::Wasm32, Self::Wasm64];

    fn bits(self) -> u32 {
        match self {
            Self::Wasm32 => 32,
            Self::Wasm64 => 64,
        }
    }

    fn flags(self) -> &'static [&'static str] {
        match self {
            Self::Wasm32 => &[],
            Self::Wasm64 => &[MEMORY64],
        }
    }
}

struct Sdk {
    root: PathBuf,
    llvm: PathBuf,
}

impl Sdk {
    fn from_environment() -> Self {
        let root = required_path("BALD_TEST_EMSDK").canonicalize().expect("resolve the activated Emscripten SDK");
        let llvm = root.join("upstream/bin");
        Self { root, llvm }
    }

    fn overlay(&self, destination: &Path, linker: &Path) {
        fs::create_dir_all(destination).unwrap();
        for entry in fs::read_dir(&self.llvm).unwrap() {
            let entry = entry.unwrap();
            let source = if entry.file_name() == "wasm-ld" { linker.to_path_buf() } else { entry.path() };
            symlink(source, destination.join(entry.file_name())).unwrap();
        }
    }

    fn tools(&self, work: &Path, linker: &Path, partial: bool) -> PathBuf {
        let overlay = work.join("llvm");
        let driver = workspace().join("scripts/wasm-partial-driver.py");
        self.overlay(&overlay, if partial { &driver } else { linker });
        overlay
    }

    fn tool(&self, file: &str) -> PathBuf {
        self.root.join("upstream/emscripten").join(file)
    }

    fn command(&self, work: &Path, program: impl AsRef<OsStr>) -> Command {
        let mut cmd = Command::new(program);
        cmd.current_dir(work).envs([
            ("EMCC_CORES", "2"),
            ("BINARYEN_CORES", "2"),
            ("BALD_THREADS", "2"),
            ("EMCC_SKIP_SANITY_CHECK", "1"),
        ]);
        let config = self.root.join(".emscripten");
        if config.is_file() {
            cmd.env("EM_CONFIG", config);
        }
        cmd
    }

    fn compile(&self, work: &Path, llvm: &Path, real_linker: Option<&Path>, compiler: &str) -> Command {
        let mut cmd = self.command(work, self.tool(compiler));
        cmd.env("EM_LLVM_ROOT", llvm);
        if let Some(real_linker) = real_linker {
            cmd.env("BALD_REAL_LINKER", real_linker);
        }
        cmd
    }

    fn node(&self) -> OsString {
        std::env::var_os("NODE").unwrap_or_else(|| "node".into())
    }

    fn run_node(&self, work: &Path, node: &OsStr, args: impl IntoIterator<Item = impl AsRef<OsStr>>) -> Output {
        let mut cmd = self.command(work, node);
        cmd.args(args);
        let (output, timeout) = output_with_timeout(&mut cmd, Duration::from_secs(60));
        assert!(!timeout, "{cmd:?} timed out");
        output
    }
}

struct Dynamic<'a> {
    sdk: &'a Sdk,
    work: PathBuf,
    linker: &'a Path,
    llvm: PathBuf,
    partial: bool,
    main_linker: bool,
    width: Width,
}

impl<'a> Dynamic<'a> {
    fn new(sdk: &'a Sdk, work: PathBuf, linker: &'a Path, partial: bool, main_linker: bool, width: Width) -> Self {
        fs::create_dir_all(&work).unwrap();
        let llvm = sdk.tools(&work, linker, partial);
        Self { sdk, work, linker, llvm, partial, main_linker, width }
    }

    fn write(&self, file: &str, source: &str) {
        fs::write(self.work.join(file), source).unwrap();
    }

    fn compile(&self, with_bald: bool, args: impl IntoIterator<Item = impl AsRef<OsStr>>, name: &str) {
        let llvm = if with_bald { &self.llvm } else { &self.sdk.llvm };
        checked(
            self.sdk
                .compile(&self.work, llvm, self.partial.then_some(self.linker), "emcc")
                .args(self.width.flags())
                .args(args)
                .args(["-o", name]),
            &self.work.join(format!("{name}.log")),
        );
    }

    fn run(&self, args: &[&str]) -> Output {
        self.sdk.run_node(&self.work, &self.sdk.node(), args)
    }
}

fn expect_stdout(output: &Output, expected: &str) {
    assert!(
        output.status.success() && String::from_utf8_lossy(&output.stdout).trim() == expected,
        "expected {expected:?}, got {}\nstdout: {}\nstderr: {}",
        output.status,
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr),
    );
}

fn partial_links(modes: &str) -> impl Iterator<Item = bool> + '_ {
    modes.split(',').map(|mode| match mode {
        "direct" => false,
        "partial" => true,
        _ => panic!("unknown Emscripten link mode {mode:?}"),
    })
}

fn dynamic_routes() -> Vec<(bool, bool)> {
    let modes = std::env::var("BALD_EMSCRIPTEN_LINK_MODES").unwrap_or_else(|_| "direct,partial".into());
    let hosts = std::env::var("BALD_EMSCRIPTEN_HOST_LINKERS").unwrap_or_else(|_| "sdk,bald".into());
    partial_links(&modes)
        .flat_map(|partial| {
            hosts.split(',').map(move |host| {
                let bald = match host {
                    "sdk" => false,
                    "bald" => true,
                    _ => panic!("unknown Emscripten host linker {host:?}"),
                };
                (partial, bald)
            })
        })
        .collect()
}

fn work_directory(suite: &str) -> PathBuf {
    let root = directory("BALD_EMSCRIPTEN_DIRECTORY", "bald-emscripten-");
    let work = tempfile::Builder::new().prefix(&format!("{suite}-")).tempdir_in(root).unwrap().keep();
    eprintln!("Emscripten {suite} work directory: {}", work.display());
    work
}
