//! Execute explicitly i386 fixtures natively, with an optional ENOEXEC runner.

use std::io;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};

/// Apply the same configuration to native and runner commands. Callers
/// supply only i386 images; successful native execution always takes priority.
/// The runner variable names one executable, without shell argument parsing.
pub fn output(image: &Path, configure: impl Fn(&mut Command)) -> io::Result<Output> {
    let mut native = Command::new(image);
    configure(&mut native);
    match native.output() {
        Err(error) if error.raw_os_error() == Some(8) => {
            let Some(runner) = std::env::var_os("BALD_TEST_I386_RUNNER") else {
                return Err(error);
            };
            let mut fallback = Command::new(runner);
            fallback.arg(image);
            configure(&mut fallback);
            fallback.output()
        }
        result => result,
    }
}

pub fn run(image: &Path) -> io::Result<Output> {
    output(image, |_| {})
}

/// The native default is unchanged; cross fixtures may name a genuine loader.
pub fn loader() -> PathBuf {
    std::env::var_os("BALD_TEST_I386_LOADER").map_or_else(|| PathBuf::from("/lib/ld-linux.so.2"), PathBuf::from)
}

/// Whether `compiler -m32` builds and links a trivial program with the host's
/// own linker: the 32-bit C library, startup files and libgcc (and, for a C++
/// driver, libstdc++) are installed. Says "skipping:" when not; probed once
/// per compiler.
pub fn toolchain(compiler: &str) -> bool {
    static PROBED: std::sync::Mutex<Vec<(String, bool)>> = std::sync::Mutex::new(Vec::new());
    let mut probed = PROBED.lock().unwrap_or_else(std::sync::PoisonError::into_inner);
    let ok = match probed.iter().find(|(name, _)| name == compiler) {
        Some(&(_, ok)) => ok,
        None => {
            let ok = tempfile::tempdir().is_ok_and(|dir| {
                let source = dir.path().join("probe.c");
                std::fs::write(&source, "int main(void) { return 0; }\n").is_ok()
                    && Command::new(compiler)
                        .args(["-m32", "-x", "c"])
                        .arg(&source)
                        .args(["-x", "none", "-o"])
                        .arg(dir.path().join("probe"))
                        .output()
                        .is_ok_and(|output| output.status.success())
            });
            probed.push((compiler.to_owned(), ok));
            ok
        }
    };
    if !ok {
        eprintln!("skipping: {compiler} -m32 cannot build and link a program (no 32-bit runtime libraries)");
    }
    ok
}
