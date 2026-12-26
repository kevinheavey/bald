//! Warnings of modules that ThinLTO's cache could answer for.

use bald_test_support_base::elf_tools::available;
use bald_test_support_base::{bald_as, elf_core::default_cache_dir};
use bald_test_support_drivers::CheckedCommand;
use bald_test_support_incremental::working_directory;
use std::path::Path;
use std::process::Command;

/// (Driver, bitcode target, link options, `--fatal-warnings`, `--thinlto-cache-dir=`)
type Driver = (&'static str, &'static str, &'static [&'static str], &'static str, &'static [&'static str]);
const DRIVERS: [Driver; 4] = [
    (
        "ld.lld",
        "x86_64-linux-gnu",
        &["--export-dynamic", "-e", "frame", "-o", "out"],
        "--fatal-warnings",
        &["--thinlto-cache-dir=named"],
    ),
    (
        "wasm-ld",
        "wasm32-unknown-unknown",
        &["--no-entry", "--export-all", "-o", "out"],
        "--fatal-warnings",
        &["--thinlto-cache-dir=named"],
    ),
    (
        "lld-link",
        "x86_64-pc-windows-msvc",
        &["/dll", "/noentry", "/nodefaultlib", "/out:out"],
        "/WX",
        &["/lldltocache:named"],
    ),
    (
        "ld64.lld",
        "arm64-apple-macos",
        &["-arch", "arm64", "-platform_version", "macos", "12", "12", "-dylib", "-o", "out"],
        "-fatal_warnings",
        &["-cache_path_lto", "named"],
    ),
];

fn compile(dir: &Path, name: &str, target: &str, source: &str) {
    std::fs::write(dir.join("source.c"), source).unwrap();
    Command::new("clang")
        .current_dir(dir)
        .args([&format!("--target={target}"), "-O1", "-flto=thin", "-ffreestanding", "-fno-stack-protector"])
        .args(["-Wframe-larger-than=1000", "-c", "source.c", "-o", name])
        .checked_as("clang");
}

fn cached(dir: &Path) -> usize {
    let entries = std::fs::read_dir(dir).into_iter().flatten().flatten();
    entries
        .map(|entry| match entry.path().is_dir() {
            true => cached(&entry.path()),
            false => usize::from(entry.file_name().to_string_lossy().starts_with("llvmcache-")),
        })
        .sum()
}

/// A second link took the module that warned from the cache and did not warn,
/// so that a build with `--fatal-warnings` failed once and then passed.
#[test]
fn a_cached_module_does_not_lose_its_warning() {
    if !available("clang") {
        eprintln!("skipping: clang not found");
        return;
    }
    for ((driver, target, options, fatal, named), name_cache) in
        DRIVERS.into_iter().flat_map(|driver| [(driver, false), (driver, true)])
    {
        // ELF links use LLVM's gold plugin, which Windows has none of.
        if driver == "ld.lld" && cfg!(windows) {
            continue;
        }
        let dir = tempfile::tempdir().unwrap();
        let dir = working_directory(dir.path());
        let export = if driver == "lld-link" { "__declspec(dllexport)" } else { "" };
        let small = |value: u32| format!("{export} int quiet(void) {{ return {value}; }}");
        let large = format!(
            "__attribute__((noinline)) void use(char *p) {{ *p = 1; __asm__(\"\"); }}\n\
             {export} int frame(void) {{ char b[3000]; use(b); return b[3]; }}"
        );
        compile(&dir, "large.o", target, &large);
        compile(&dir, "small.o", target, &small(1));
        let link = |extra: &[&str]| {
            let output = Command::new(bald_as(&dir, driver))
                .current_dir(&dir)
                .args(["large.o", "small.o", "--incremental"])
                .args(options)
                .args(if name_cache { named } else { &[] })
                .args(extra)
                .output()
                .unwrap();
            let stderr = String::from_utf8_lossy(&output.stderr).into_owned();
            assert_eq!(stderr.matches("stack frame size").count(), 1, "{driver}: {stderr}");
            (output.status.success(), stderr)
        };
        let cache = if name_cache {
            dir.join("named")
        } else {
            default_cache_dir(&dir.join("out")).join("out.bald-cache.thinlto")
        };
        for _ in 0..3 {
            let (linked, stderr) = link(&[fatal]);
            assert!(!linked, "{driver}: {stderr}");
            assert_eq!(cached(&cache), 1, "{driver}: the module without a warning stays cached");
        }
        // The later links find an unchanged output.
        for _ in 0..3 {
            let (linked, stderr) = link(&[]);
            assert!(linked, "{driver}: {stderr}");
        }
        assert!(!link(&[fatal]).0, "{driver}");
        compile(&dir, "small.o", target, &small(2));
        assert!(link(&[]).0, "{driver}");
        assert_eq!(cached(&cache), 2, "{driver}: both modules without a warning");
    }
}
