#![forbid(unsafe_code)]
use std::env;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

const X86_64_GNU: &str = "x86_64-unknown-linux-gnu";

/// The universal binary also uses packed relocations in its static PIE.
pub fn universal() {
    if env::var("TARGET").as_deref() == Ok(X86_64_GNU) {
        configure(&["bald"]);
    }
}

/// Standalone frontends probe compact relocations on all native GNU/Linux
/// release builds with a dynamic C runtime.
pub fn standalone(binaries: &[&str]) {
    if !static_runtime() {
        configure(binaries);
    }
}

fn static_runtime() -> bool {
    env::var("CARGO_CFG_TARGET_FEATURE").is_ok_and(|f| f.split(',').any(|f| f == "crt-static"))
}

fn configure(binaries: &[&str]) {
    println!("cargo:rerun-if-changed=build.rs");
    for name in ["RUSTC_LINKER", "RUSTC", "PATH"] {
        println!("cargo:rerun-if-env-changed={name}");
    }
    let target = env::var("TARGET").unwrap_or_default();
    if !target.ends_with("-linux-gnu")
        || env::var("HOST").unwrap_or_default() != target
        || env::var("PROFILE").unwrap_or_default() != "release"
    {
        return;
    }
    let driver = env::var("RUSTC_LINKER").unwrap_or_else(|_| "cc".into());
    let output = PathBuf::from(env::var_os("OUT_DIR").expect("Cargo supplies OUT_DIR"));
    let source = output.join("runtime-probe.rs");
    if fs::write(
        &source,
        r#"fn main() {
    std::panic::set_hook(Box::new(|_| {}));
    assert!(std::thread::spawn(|| std::panic::catch_unwind(|| panic!("probe")).is_err()).join().unwrap());
}
"#,
    )
    .is_err()
    {
        return;
    }
    let try_flag = |flag: &str| {
        if probe(&source, &output, &driver, flag) {
            for binary in binaries {
                println!("cargo:rustc-link-arg-bin={binary}={flag}");
            }
        }
    };
    try_flag("-Wl,-z,pack-relative-relocs");
    // With a static C runtime, -no-pie would leave a static executable
    // asking for a dynamic loader it has no use for.
    if target != X86_64_GNU || static_runtime() {
        return;
    }
    // The universal PIE paid ~300 copy-on-write faults (~0.6 ms) to
    // relocate pointer data at each start. Keep the objects PIC and fix
    // the main executable's addresses only at the final link.
    try_flag("-no-pie");
    // Rust's std asks for -lgcc_s, the shared unwinder, whose load and
    // symbol binding cost every start ~60 us of CPU before `main` (about 1%
    // of a short link). GCC's own -static-libgcc links the same unwinder
    // from libgcc_eh.a instead; rustc offers no switch for it, so a search
    // directory ahead of the compiler's answers -lgcc_s with that archive.
    // Panics then unwind through the executable's own copy; plugins that
    // use libgcc_s still load theirs.
    if let Some(directory) = static_unwinder(&driver, &output) {
        try_flag(&format!("-L{}", directory.display()));
    }
}

/// A directory whose libgcc_s.a is a linker script naming the C compiler's
/// libgcc_eh.a, or None when the compiler has no such archive.
fn static_unwinder(driver: &str, output: &Path) -> Option<PathBuf> {
    let printed = Command::new(driver).arg("-print-file-name=libgcc_eh.a").output().ok()?;
    let archive = PathBuf::from(String::from_utf8(printed.stdout).ok()?.trim());
    // The driver echoes the bare name when it has no such file.
    if !printed.status.success() || !archive.is_absolute() || !archive.is_file() {
        return None;
    }
    let directory = output.join("static-unwinder");
    fs::create_dir_all(&directory).ok()?;
    fs::write(directory.join("libgcc_s.a"), format!("INPUT(\"{}\")\n", archive.display())).ok()?;
    Some(directory)
}

fn probe(source: &Path, directory: &Path, driver: &str, flag: &str) -> bool {
    let binary = directory.join("runtime-probe");
    let mut command = Command::new(env::var_os("RUSTC").unwrap_or_else(|| "rustc".into()));
    command
        .arg(source)
        .args(["--crate-name", "bald_runtime_probe", "-C", "opt-level=1"])
        .arg("-C")
        .arg(format!("linker={driver}"))
        .arg("-o")
        .arg(&binary)
        .arg("-C")
        .arg(format!("link-arg={flag}"));
    command.output().is_ok_and(|result| result.status.success() && result.stderr.is_empty())
        && Command::new(binary).output().is_ok_and(|result| result.status.success())
}
