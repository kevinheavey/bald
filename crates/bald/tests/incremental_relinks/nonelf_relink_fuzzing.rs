#![cfg(target_os = "linux")]
use bald_test_support_base::bald_as;
use bald_test_support_base::elf_tools::available;
use bald_test_support_drivers::CheckedCommand;
use bald_test_support_drivers::write_fixture;
use std::path::{Path, PathBuf};
use std::process::Command;

fn clang_macho(dir: &Path, name: &str, source: &str) -> PathBuf {
    let c = write_fixture(dir.join(format!("{name}.c")), source);
    let object = dir.join(format!("{name}.o"));
    Command::new("clang")
        .args(["--target=x86_64-apple-macos11", "-O1", "-c"])
        .arg(&c)
        .arg("-o")
        .arg(&object)
        .checked_output();
    object
}

fn ld64(dir: &Path, cache: &str, out: &Path, extra: &[&str], inputs: &[&Path]) -> String {
    let link = bald_as(dir, "ld64.lld");
    let output = Command::new(&link)
        .env("BALD_CACHE", cache)
        .args(["--stats", "-arch", "x86_64", "-platform_version", "macos", "11.0", "11.0", "-dylib"])
        .args(extra)
        .args(inputs)
        .arg("-o")
        .arg(out)
        .checked_output();
    String::from_utf8_lossy(&output.stderr).into_owned()
}

/// The `_f` line of the image's export trie, without its address.
fn export_of_f(image: &Path) -> String {
    let output = Command::new("llvm-objdump").args(["--macho", "--exports-trie"]).arg(image).output().unwrap();
    String::from_utf8_lossy(&output.stdout)
        .lines()
        .find_map(|line| line.split_once("  _f").map(|(_, rest)| format!("_f{rest}")))
        .unwrap_or_default()
}

/// A changed object's new external names must not be names an unchanged object
/// referenced, even when the new definition is only weak.
#[test]
fn macho_patch_lets_a_new_weak_definition_preempt_an_archive_member() {
    bald_test_support_host_tools::skip_unless!(
        available("clang") && available("llvm-ar") && available("llvm-objdump"),
        "skipping: needs clang, llvm-ar and llvm-objdump"
    );
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    let m0 = clang_macho(dir, "m0", "int f(int);\nint run(void) { return f(33); }\n");
    let m1 = clang_macho(dir, "m1", "int unrelated(int x) { return x; }\n");
    let m2 = clang_macho(dir, "m2", "int f(int x) { return x * 79 + 4989; }\n");
    let archive = dir.join("libm.a");
    Command::new("llvm-ar").arg("rcs").arg(&archive).arg(&m2).checked_output();
    let image = dir.join("out.dylib");
    let cache = dir.join("app.cache");
    let cache = cache.to_str().unwrap();
    let inputs = [m0.as_path(), m1.as_path(), archive.as_path()];
    ld64(dir, cache, &image, &["--incremental"], &inputs);
    clang_macho(
        dir,
        "m1",
        "int unrelated(int x) { return x; }\n__attribute__((weak)) int f(int x) { return x * 5 + 889; }\n",
    );
    let stats = ld64(dir, cache, &image, &["--incremental"], &inputs);
    let fresh_dir = dir.join("fresh");
    std::fs::create_dir(&fresh_dir).unwrap();
    let fresh = fresh_dir.join("out.dylib");
    ld64(dir, "0", &fresh, &["--incremental"], &inputs);
    assert_eq!(export_of_f(&fresh), "_f [weak_def]", "fresh link resolves f to the weak loose definition");
    let body = Command::new("llvm-objdump")
        .args(["-d", "--no-show-raw-insn", "--disassemble-symbols=_f"])
        .arg(&image)
        .output()
        .unwrap();
    let body = String::from_utf8_lossy(&body.stdout).into_owned();
    assert_eq!(
        export_of_f(&image),
        export_of_f(&fresh),
        "the relinked dylib must export the weak loose f like a fresh link\n{stats}"
    );
    assert!(body.contains("0x379"), "_f must be m1.o's body (x * 5 + 889):\n{body}\n{stats}");
}
