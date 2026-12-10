use std::ffi::OsString;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::Duration;

use bald_test_support_base::bald_as;
use bald_test_support_pe::pe::{P, has, output_with_timeout, pe_command, run};

pub const GNU: &str = "x86_64-pc-windows-gnu";
pub const GCC: &str = "x86_64-w64-mingw32-gcc";
pub const MSVC: &str = "x86_64-pc-windows-msvc";
pub const GNU32: &str = "i686-pc-windows-gnu";
pub const MSVC32: &str = "i686-pc-windows-msvc";

pub const NO_CORE: &str = r#"
#![feature(no_core, lang_items)]
#![allow(internal_features)]
#![no_core]
#[lang = "pointee_sized"]
pub trait PointeeSized {}
#[lang = "meta_sized"]
pub trait MetaSized: PointeeSized {}
#[lang = "sized"]
pub trait Sized: MetaSized {}
#[lang = "drop_glue"]
pub unsafe fn drop_glue<T: ?Sized>(_: &mut T) {}
"#;

pub fn rustc() -> Command {
    Command::new(
        std::env::var_os("BALD_TEST_RUSTC")
            .or_else(|| std::env::var_os("RUSTC"))
            .unwrap_or_else(|| OsString::from("rustc")),
    )
}

pub fn has_rust_1_102() -> bool {
    static VERSION: std::sync::OnceLock<(u32, u32)> = std::sync::OnceLock::new();
    *VERSION.get_or_init(|| {
        let output = run(rustc().arg("--version"));
        let mut fields = output.split_ascii_whitespace().nth(1).unwrap().split('.');
        (fields.next().unwrap().parse().unwrap(), fields.next().unwrap().parse().unwrap())
    }) >= (1, 102)
}

pub fn has_target(target: &str) -> bool {
    target_libdir(target)
        .read_dir()
        .is_ok_and(|entries| entries.flatten().any(|entry| entry.file_name().to_string_lossy().starts_with("libcore-")))
}

pub fn target_libdir(target: &str) -> PathBuf {
    PathBuf::from(run(rustc().args(["--print", "target-libdir", "--target", target])).trim())
}

pub struct Case {
    pub temp: P,
    pub target: &'static str,
}

impl Case {
    pub fn new(target: &'static str) -> Self {
        Self { temp: P::new(), target }
    }

    pub fn path(&self, name: &str) -> PathBuf {
        self.temp.path(name)
    }

    pub fn source(&self, name: &str, source: &str) {
        fs::write(self.path(name), source).unwrap();
    }

    pub fn rustc(&self, source: &str) -> Command {
        let mut command = rustc();
        command.current_dir(self.temp.dir.path()).args(["--edition=2021", "--target", self.target, "-L."]);
        command.arg(source);
        command
    }

    pub fn msvc_rustc(&self, source: &str) -> Command {
        let linker = bald_as(self.temp.dir.path(), "lld-link");
        let mut command = self.rustc(source);
        command.arg("-C").arg(linker_setting(&linker)).arg("-Clinker-flavor=msvc").env("BALD_CACHE", "0");
        command
    }

    pub fn gnu_driver(&self, driver: &str) -> Command {
        let mut command = Command::new(driver);
        command.current_dir(self.temp.dir.path()).arg(self.gnu_prefix("-B")).env("BALD_CACHE", "0");
        command
    }

    pub fn gnu_rustc(&self, source: &str) -> Command {
        let mut command = self.rustc(source);
        command
            .arg(format!("-Clinker={}", self.gcc()))
            .arg("-C")
            .arg(self.gnu_prefix("link-arg=-B"))
            // Rust's DLL references use explicit import records. Keep the MinGW
            // startup's direct CRT calls on the regular archive providers too.
            .arg("-Clink-arg=-Wl,--disable-auto-import")
            .env("BALD_CACHE", "0");
        command
    }

    pub fn gcc(&self) -> &'static str {
        if self.target == GNU32 { "i686-w64-mingw32-gcc" } else { GCC }
    }

    fn gnu_prefix(&self, option: &str) -> OsString {
        let linker = self.path(&format!("ld{}", std::env::consts::EXE_SUFFIX));
        if !linker.exists() {
            bald_as(self.temp.dir.path(), "ld");
        }
        let mut prefix = OsString::from(option);
        prefix.push(self.temp.dir.path());
        prefix.push(std::path::MAIN_SEPARATOR_STR);
        prefix
    }

    pub fn msvc_link(&self) -> Command {
        let mut command = Command::new(bald_as(self.temp.dir.path(), "lld-link"));
        command.current_dir(self.temp.dir.path()).arg("--no-fork").env("BALD_CACHE", "0");
        command
    }

    pub fn execute(&self, image: &str, args: &[&str], status: i32) -> Option<String> {
        let mut command = pe_command(&self.path(image))?;
        command.current_dir(self.temp.dir.path()).args(args);
        let (output, timed_out) = output_with_timeout(&mut command, Duration::from_secs(60));
        assert!(!timed_out, "{command:?} timed out");
        assert_eq!(output.status.code(), Some(status), "{command:?}: {output:?}");
        Some(String::from_utf8(output.stdout).unwrap().replace("\r\n", "\n"))
    }
}

pub fn gnu_tools() -> bool {
    if has_target(GNU) && has(GCC) {
        return true;
    }
    eprintln!("requires {GNU} and {GCC}");
    false
}

pub fn msvc_std() -> bool {
    msvc_std_target(MSVC)
}

pub fn msvc_std_target(target: &str) -> bool {
    if has_target(target) && (cfg!(all(windows, target_env = "msvc")) || std::env::var_os("LIB").is_some()) {
        return true;
    }
    eprintln!("requires {target} and the MSVC SDK");
    false
}

fn linker_setting(linker: &Path) -> OsString {
    let mut setting = OsString::from("linker=");
    setting.push(linker);
    setting
}

pub fn windows_cases() -> impl Iterator<Item = Case> {
    [msvc_std().then_some(MSVC), gnu_tools().then_some(GNU)].into_iter().flatten().map(Case::new)
}

impl Case {
    pub fn link_rustc(&self, source: &str) -> Command {
        if self.target.ends_with("-msvc") { self.msvc_rustc(source) } else { self.gnu_rustc(source) }
    }

    pub fn rust_dll(&self, source: &str, kind: &str, name: &str, args: &[&str]) {
        let mut command = self.link_rustc(source);
        command.args(["--crate-type", kind, "--crate-name", name]).args(args);
        if !kind.contains(',') {
            command.args(["-o", &format!("{name}.dll")]);
        }
        if self.target == GNU {
            command.arg(format!("-Clink-arg=-Wl,--out-implib,lib{name}.dll.a"));
        }
        run(&mut command);
        assert!(self.path(&self.import_lib_name(name)).is_file());
        if self.target == GNU {
            for runtime in ["libgcc_s_seh-1.dll", "libwinpthread-1.dll"] {
                let found = run(Command::new(GCC).arg(format!("-print-file-name={runtime}")));
                let path = Path::new(found.trim());
                if path.is_file() {
                    fs::copy(path, self.path(runtime)).unwrap();
                }
            }
        }
    }

    pub fn import_lib_name(&self, name: &str) -> String {
        if self.target == MSVC { format!("{name}.dll.lib") } else { format!("lib{name}.dll.a") }
    }

    pub fn stage_std_dll(&self) -> PathBuf {
        let dll = self.std_artifact("std-", ".dll");
        fs::copy(&dll, self.temp.dir.path().join(dll.file_name().unwrap())).unwrap();
        dll
    }

    pub fn std_import_lib(&self) -> PathBuf {
        if self.target == MSVC { self.std_artifact("std-", ".dll.lib") } else { self.std_artifact("libstd-", ".dll.a") }
    }

    fn std_artifact(&self, prefix: &str, suffix: &str) -> PathBuf {
        let dir = target_libdir(self.target);
        let matches: Vec<_> = fs::read_dir(&dir)
            .unwrap()
            .map(|entry| entry.unwrap().path())
            .filter(|path| {
                let name = path.file_name().unwrap().to_string_lossy();
                name.starts_with(prefix) && name.ends_with(suffix)
            })
            .collect();
        assert_eq!(matches.len(), 1, "expected one {prefix}*{suffix} in {dir:?}: {matches:?}");
        matches.into_iter().next().unwrap()
    }
}
