//! Build `launcher/main.rs` into a standalone executable for Windows targets.

use std::env;
use std::path::PathBuf;
use std::process::Command;

fn main() {
    println!("cargo::rerun-if-changed=launcher/main.rs");
    if env::var_os("CARGO_CFG_WINDOWS").is_none() {
        return;
    }
    let manifest = PathBuf::from(env::var_os("CARGO_MANIFEST_DIR").expect("CARGO_MANIFEST_DIR"));
    let out = PathBuf::from(env::var_os("OUT_DIR").expect("OUT_DIR"));
    let launcher = out.join("bald-pe-run.exe");
    let rustc = env::var_os("RUSTC").expect("RUSTC");
    let target = env::var("TARGET").expect("TARGET");
    let mut command = Command::new(&rustc);
    command
        .args(["--edition=2024", "--crate-type=bin", "--crate-name=bald_pe_run", "-Copt-level=1", "--target"])
        .arg(&target)
        .arg(manifest.join("launcher/main.rs"))
        .arg("-o")
        .arg(&launcher);
    if let Some(linker) = env::var_os("RUSTC_LINKER") {
        let mut option = std::ffi::OsString::from("linker=");
        option.push(linker);
        command.arg("-C").arg(option);
    }
    let status = command.status().unwrap_or_else(|error| panic!("run {}: {error}", rustc.display()));
    assert!(status.success(), "building the PE launcher failed: {status}");
    println!("cargo::rustc-env=BALD_PE_RUN_LAUNCHER={}", launcher.display());
}
