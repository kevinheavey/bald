#![cfg(target_os = "linux")]
//! An explicit cache path that already names some other file is refused, not
//! replaced. `--cache keep.o main.o` reads `keep.o` as the cache path, and the
//! link used to overwrite that object (or any text file) with cache data.

use bald_test_support_base::bald_executable;
use std::path::Path;
use std::process::{Command, Output};

fn compile(dir: &Path, target: &str, source: &str, object: &str) -> bool {
    std::fs::write(dir.join("in.c"), source).unwrap();
    Command::new("clang")
        .current_dir(dir)
        .args([&format!("--target={target}"), "-c", "in.c", "-o", object])
        .status()
        .is_ok_and(|status| status.success())
}

fn link(dir: &Path, flavor: &str, args: &[&str]) -> Output {
    Command::new(bald_executable())
        .current_dir(dir)
        .env_remove("BALD_CACHE")
        .args(["-flavor", flavor, "--no-fork"])
        .args(args)
        .output()
        .unwrap()
}

fn refuses(dir: &Path, flavor: &str, args: &[&str], victim: &str) {
    let before = std::fs::read(dir.join(victim)).unwrap();
    let out = link(dir, flavor, args);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(!out.status.success() && stderr.contains("is not a Bald cache"), "{flavor} {args:?}: {stderr}");
    assert_eq!(std::fs::read(dir.join(victim)).unwrap(), before, "{flavor} {args:?} replaced {victim}");
}

fn succeeds(dir: &Path, flavor: &str, args: &[&str]) {
    let out = link(dir, flavor, args);
    assert!(out.status.success(), "{flavor} {args:?}: {}", String::from_utf8_lossy(&out.stderr));
}

#[test]
fn a_cache_path_naming_another_file_is_refused() {
    let dir = tempfile::tempdir().unwrap();
    let dir = dir.path();
    let elf = "int foo(void) { return 0; }\nvoid _start(void) { foo(); }\n";
    if !compile(dir, "x86_64-linux-gnu", elf, "main.o") {
        eprintln!("skipping: clang cannot compile for x86_64-linux-gnu");
        return;
    }
    std::fs::copy(dir.join("main.o"), dir.join("keep.o")).unwrap();
    std::fs::write(dir.join("notes.txt"), "hello\n").unwrap();
    refuses(dir, "ld.lld", &["--cache", "keep.o", "main.o", "-o", "out"], "keep.o");
    refuses(dir, "ld.bfd", &["--cache=notes.txt", "main.o", "-o", "out"], "notes.txt");
    // A real cache is reused, and an empty file holds nothing to lose.
    std::fs::write(dir.join("empty"), "").unwrap();
    for cache in ["--cache=cache", "--cache=cache", "--cache=empty"] {
        succeeds(dir, "ld.lld", &[cache, "main.o", "-o", "out"]);
    }
    assert!(std::fs::read(dir.join("cache")).unwrap().starts_with(b"BALDHCF\0"));

    let coff = "int foo(void) { return 0; }\nint mainCRTStartup(void) { return foo(); }\n";
    if compile(dir, "x86_64-pc-windows-msvc", coff, "main.obj") {
        refuses(
            dir,
            "lld-link",
            &["--cache=notes.txt", "/out:a.exe", "/subsystem:console", "/debug", "main.obj"],
            "notes.txt",
        );
    }
    if compile(dir, "wasm32", "int main(void) { return 0; }\n", "main.wasm.o") {
        refuses(
            dir,
            "wasm-ld",
            &["--cache=notes.txt", "--no-entry", "--export-all", "main.wasm.o", "-o", "a.wasm"],
            "notes.txt",
        );
    }
}
