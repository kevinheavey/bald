//! wasm-ld LTO object outputs that Bald wrote differently from LLD 23,
//! found in a fifth CLI audit. These are regression tests for open bugs:
//! each fails until its bug is fixed.

use bald_test_support_base::bald_as;
use bald_test_support_base::elf_tools::tools_available;
use bald_test_support_drivers::CheckedCommand;
use bald_test_support_drivers::write_fixture;
use bald_test_support_host_tools::skip_unless;
use std::path::Path;
use std::process::Command;

const A: &str = "int bar(int);\n__attribute__((export_name(\"foo\"))) int foo(int x)\
                 {int s=0;for(int i=0;i<x;i++)s+=i*bar(i);return s;}\n";
const B: &str = "int bar(int x){return x*3+1;}\n";

/// Compile `source` to `dir/<out>` with `clang --target=wasm32 -O2 -flto=<mode>`.
fn bitcode(dir: &Path, source: &str, mode: &str, out: &str) {
    let src = write_fixture(dir.join(format!("{out}.c")), source);
    let status = Command::new("clang")
        .args(["--target=wasm32", "-O2", &format!("-flto={mode}"), "-c"])
        .input_output(&src, dir.join(out))
        .status()
        .unwrap();
    assert!(status.success(), "clang {out}");
}

fn link(dir: &Path, args: &[&str]) {
    let out = Command::new(bald_as(dir, "wasm-ld")).current_dir(dir).args(args).output().unwrap();
    assert!(out.status.success(), "wasm-ld {args:?}: {}", String::from_utf8_lossy(&out.stderr));
}

/// ThinLTO `--lto-obj-path=op` numbers the native objects by LTO task:
/// `op` is task 0 (the regular-LTO module, empty here), `op1` and `op2`
/// the two ThinLTO modules. Bald numbered them from 0, so `op` held the
/// first ThinLTO module and there was no `op2`.
#[test]
fn thin_obj_path_files_are_numbered_by_task() {
    skip_unless!(tools_available(&["clang", "llvm-nm"]));
    let temporary = tempfile::tempdir().unwrap();
    let dir = temporary.path();
    bitcode(dir, A, "thin", "a.o");
    bitcode(dir, B, "thin", "b.o");
    link(dir, &["--no-entry", "-o", "out.wasm", "a.o", "b.o", "--lto-obj-path=op"]);
    assert!(dir.join("op2").is_file(), "no op2");
    let nm = Command::new("llvm-nm").arg(dir.join("op")).output().unwrap();
    let symbols = String::from_utf8_lossy(&nm.stdout);
    assert!(!symbols.contains("foo") && !symbols.contains("bar"), "op is not the empty task 0: {symbols}");
}

/// With `--thinlto-index-only` and `--lto-obj-path`, wasm-ld still compiles
/// the full-LTO modules and writes them to the obj path, so a distributed
/// ThinLTO build keeps their code. Bald wrote no `op`.
#[test]
fn index_only_writes_the_full_lto_object() {
    skip_unless!(tools_available(&["clang"]));
    let temporary = tempfile::tempdir().unwrap();
    let dir = temporary.path();
    bitcode(dir, A, "thin", "a.o");
    bitcode(dir, B, "full", "b.o");
    link(dir, &["--no-entry", "-o", "out.wasm", "a.o", "b.o", "--thinlto-index-only=lst", "--lto-obj-path=op"]);
    assert!(dir.join("op").is_file(), "no op");
}
