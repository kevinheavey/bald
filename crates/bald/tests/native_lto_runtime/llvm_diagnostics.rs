//! LLVM's own diagnostics from the LTO helper, as each driver reports them.

use bald_test_support_base::bald_as;
use bald_test_support_base::elf_tools::available;
use std::path::Path;
use std::process::{Command, Output};

/// (Driver, bitcode target, link options, `--fatal-warnings`)
const DRIVERS: [(&str, &str, &[&str], &str); 3] = [
    ("wasm-ld", "wasm32-unknown-unknown", &["-o", "out"], "--fatal-warnings"),
    ("lld-link", "x86_64-pc-windows-msvc", &["/entry:_start", "/subsystem:console", "/out:out"], "/WX"),
    (
        "ld64.lld",
        "arm64-apple-macos",
        &["-arch", "arm64", "-platform_version", "macos", "12", "12", "-dylib", "-o", "out"],
        "-fatal_warnings",
    ),
];

fn compile(dir: &Path, name: &str, target: &str, assembly: &str) {
    let source = format!("__attribute__((used)) int {name}(void) {{ __asm__({assembly:?}); return 1; }}");
    std::fs::write(dir.join(format!("{name}.c")), source).unwrap();
    let output = Command::new("clang")
        .current_dir(dir)
        .args([&format!("--target={target}"), "-flto", "-c", &format!("{name}.c"), "-o", &format!("{name}.o")])
        .output()
        .unwrap();
    assert!(output.status.success(), "{output:?}");
}

fn link(dir: &Path, driver: &str, args: &[&str]) -> (Output, String) {
    let output = Command::new(bald_as(dir, driver)).current_dir(dir).args(args).output().unwrap();
    let stderr = String::from_utf8_lossy(&output.stderr).into_owned();
    (output, stderr)
}

/// A backend warning was printed past the link's warning options: it never
/// failed a `--fatal-warnings` link, and a relink did not repeat it.
#[test]
fn a_backend_warning_obeys_the_links_warning_options() {
    if !available("clang") {
        eprintln!("skipping: clang not found");
        return;
    }
    for (driver, target, options, fatal) in DRIVERS {
        let dir = tempfile::tempdir().unwrap();
        compile(dir.path(), "_start", target, ".warning \"from assembly\"");
        let args = [&["_start.o"], options].concat();
        for _ in 0..3 {
            let (output, stderr) = link(dir.path(), driver, &args);
            assert!(output.status.success(), "{driver}: {stderr}");
            assert_eq!(stderr.matches(": from assembly").count(), 1, "{driver}: {stderr}");
        }
        let (output, stderr) = link(dir.path(), driver, &[&args[..], &[fatal]].concat());
        assert!(!output.status.success(), "{driver}: {stderr}");
        assert_eq!(stderr.matches(": from assembly").count(), 1, "{driver}: {stderr}");
    }
}

/// Backend errors were printed twice, first without saying they were errors,
/// in the order that code generation threads met them.
#[test]
fn backend_errors_are_reported_once_in_a_fixed_order() {
    if !available("clang") {
        eprintln!("skipping: clang not found");
        return;
    }
    for (driver, target, options, _) in DRIVERS {
        let dir = tempfile::tempdir().unwrap();
        compile(dir.path(), "_start", target, "bogus_one");
        compile(dir.path(), "other", target, "bogus_two");
        let mut args = [&["_start.o", "other.o"], options].concat();
        if driver == "wasm-ld" {
            args.extend(["--export=other", "--lto-partitions=2"]);
        }
        let (output, first) = link(dir.path(), driver, &args);
        assert_eq!(output.status.code(), Some(1), "{driver}: {first}");
        assert!(first.contains("error"), "{driver}: {first}");
        assert_eq!(first.matches("<inline asm>").count(), 2, "{driver}: {first}");
        for _ in 0..8 {
            assert_eq!(link(dir.path(), driver, &args).1, first, "{driver}");
        }
    }
}
