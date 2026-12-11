use std::env;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

fn main() {
    bald_lto_build_lib::allocator::allocator_exports("bald");
    println!("cargo:rerun-if-changed=build.rs");
    for name in ["RUSTC_LINKER", "RUSTC", "PATH"] {
        println!("cargo:rerun-if-env-changed={name}");
    }
    let target = env::var("TARGET").unwrap_or_default();
    if target != "x86_64-unknown-linux-gnu"
        || env::var("HOST").unwrap_or_default() != target
        || env::var("PROFILE").unwrap_or_default() != "release"
    {
        return;
    }
    let driver = env::var("RUSTC_LINKER").unwrap_or_else(|_| "cc".into());
    let output = PathBuf::from(env::var_os("OUT_DIR").expect("Cargo supplies OUT_DIR"));
    let source = output.join("runtime-probe.rs");
    fs::write(
        &source,
        "fn main() { std::panic::set_hook(Box::new(|_| {})); assert!(std::thread::spawn(|| std::panic::catch_unwind(|| panic!(\"probe\")).is_err()).join().unwrap()); }",
    )
    .expect("write runtime probe");
    let compact = "-Wl,-z,pack-relative-relocs";
    if probe(&source, &output, &driver, &[compact]) {
        println!("cargo:rustc-link-arg-bin=bald={compact}");
    }
    // A position-dependent executable has nothing for the loader to relocate.
    // As a PIE, the loader patched about 1.2 MB of pointer data (panic
    // locations, vtables, string tables) at every start: ~300 copy-on-write
    // faults and ~0.6 ms, a sixth of a small link. The objects stay PIC; only
    // the final link fixes the addresses.
    // A static C runtime links as a static PIE, which `-no-pie` would leave
    // asking for a dynamic loader it has no use for.
    let static_runtime = env::var("CARGO_CFG_TARGET_FEATURE").is_ok_and(|f| f.split(',').any(|f| f == "crt-static"));
    if !static_runtime && probe(&source, &output, &driver, &["-no-pie"]) {
        println!("cargo:rustc-link-arg-bin=bald=-no-pie");
    }
    // Rust's std asks for -lgcc_s, the shared unwinder, whose load and
    // symbol binding cost every start ~60 us of CPU before `main` (about 1%
    // of a short link). GCC's own -static-libgcc links the same unwinder
    // from libgcc_eh.a instead; rustc offers no switch for it, so a search
    // directory ahead of the compiler's answers -lgcc_s with that archive.
    // Panics then unwind through the executable's own copy; plugins that
    // use libgcc_s still load theirs.
    if !static_runtime && let Some(directory) = static_unwinder(&driver, &output) {
        let search = format!("-L{}", directory.display());
        if probe(&source, &output, &driver, &[&search]) {
            println!("cargo:rustc-link-arg-bin=bald={search}");
        }
    }
    // scripts/link-ordered.sh reads this list when it links the binary.
    println!("cargo:rerun-if-changed=symbol-order/{target}.txt");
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

fn probe(source: &Path, directory: &Path, driver: &str, flags: &[&str]) -> bool {
    let binary = directory.join("runtime-probe");
    let mut command = Command::new(env::var_os("RUSTC").unwrap_or_else(|| "rustc".into()));
    command
        .arg(source)
        .args(["--crate-name", "bald_runtime_probe", "-C", "opt-level=1"])
        .arg("-C")
        .arg(format!("linker={driver}"))
        .arg("-o")
        .arg(&binary);
    for flag in flags {
        command.arg("-C").arg(format!("link-arg={flag}"));
    }
    command.output().is_ok_and(|result| result.status.success())
        && Command::new(binary).output().is_ok_and(|result| result.status.success())
}
