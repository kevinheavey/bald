//! Rust adaptations of glibc's tst-array tests and their output comparisons.
#![cfg(all(target_os = "linux", target_arch = "x86_64", target_env = "gnu"))]

use bald_test_support_base::elf_core::{TestDir, output_ok};
use bald_test_support_base::elf_libc::glibc_static_available;
use bald_test_support_dynamic::driver::with_bald;
use std::path::{Path, PathBuf};
use std::process::Command;

fn compile(t: &TestDir, file: &str, configs: &[&str]) -> PathBuf {
    let object = t.path(file);
    let source = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/glibc/init_fini_arrays.rs");
    let mut command = Command::new("rustc");
    command.args(["--edition=2024", "--crate-type=lib", "--emit=obj", "-Cpanic=abort", "-Copt-level=2"]);
    command.arg("-Crelocation-model=pic").arg("--crate-name").arg(object.file_stem().unwrap());
    for config in configs {
        command.arg("--cfg").arg(config);
    }
    output_ok(command.arg(source).arg("-o").arg(&object), "compile Rust init/fini fixture");
    object
}

fn link(t: &TestDir, file: &str, objects: &[&Path], flags: &[&str]) -> PathBuf {
    let image = t.path(file);
    output_ok(
        with_bald("cc", t)
            .args(flags)
            .args(["-Wl,--no-as-needed", "-Wl,-rpath,$ORIGIN"])
            .args(objects)
            .arg("-o")
            .arg(&image),
        "link init/fini fixture",
    );
    image
}

fn library(t: &TestDir, configs: &[&str]) -> PathBuf {
    let object = compile(t, "arrays.o", configs);
    link(t, "arrays.so", &[&object], &["-shared", "-Wl,-soname,arrays.so"])
}

fn check(image: &Path, expected: &str) {
    let out = output_ok(Command::new(image).env_remove("LD_LIBRARY_PATH"), "run init/fini array fixture");
    assert_eq!(String::from_utf8(out.stdout).unwrap(), expected, "{}", image.display());
}

const PREINIT: &str = "preinit array 0\npreinit array 1\npreinit array 2\n";
const INIT: &str = "init\ninit array 0\ninit array 1\ninit array 2\n";
const FINI: &str = "fini array 2\nfini array 1\nfini array 0\nfini\n";
const DSO_INIT: &str = "DSO init\nDSO init array 0\nDSO init array 1\nDSO init array 2\n";
const DSO_FINI: &str = "DSO fini array 2\nDSO fini array 1\nDSO fini array 0\nDSO fini\n";

#[test]
fn tst_array1() {
    let t = TestDir::new();
    let main = compile(&t, "main.o", &[]);
    let exe = link(&t, "tst-array1", &[&main], &["-no-pie"]);
    check(&exe, &format!("{PREINIT}{INIT}{FINI}"));
}

#[test]
fn tst_array1_static() {
    if !glibc_static_available() {
        eprintln!("skipping tst-array1-static: static glibc development files unavailable");
        return;
    }
    let t = TestDir::new();
    let main = compile(&t, "main.o", &[]);
    let exe = link(&t, "tst-array1-static", &[&main], &["-static", "-no-pie"]);
    check(&exe, &format!("{PREINIT}{INIT}{FINI}"));
}

#[test]
fn tst_array2() {
    let t = TestDir::new();
    let main = compile(&t, "main.o", &[]);
    let dso = library(&t, &["dso"]);
    let exe = link(&t, "tst-array2", &[&main, &dso], &["-no-pie"]);
    check(&exe, &format!("{PREINIT}{DSO_INIT}{INIT}{FINI}{DSO_FINI}"));
}

#[test]
fn tst_array3() {
    let t = TestDir::new();
    let main = compile(&t, "main.o", &[]);
    let exe = link(&t, "tst-array3", &[&main], &["-pie"]);
    check(&exe, &format!("{PREINIT}{INIT}{FINI}"));
}

#[test]
fn tst_array4() {
    let t = TestDir::new();
    library(&t, &["dso"]);
    let main = compile(&t, "main.o", &["load_at_runtime"]);
    let exe = link(&t, "tst-array4", &[&main], &["-no-pie", "-ldl"]);
    check(&exe, &format!("{PREINIT}{INIT}{DSO_INIT}{DSO_FINI}{FINI}"));
}

#[test]
fn tst_array5() {
    let t = TestDir::new();
    let main = compile(&t, "main.o", &["check_argv"]);
    let dso = library(&t, &["dso", "check_argv"]);
    let exe = link(&t, "tst-array5", &[&main, &dso], &["-no-pie"]);
    check(
        &exe,
        "preinit array in executable: tst-array5\ninit array in DSO: tst-array5\ninit array in executable: tst-array5\n",
    );
}

#[test]
fn tst_array5_static() {
    if !glibc_static_available() {
        eprintln!("skipping tst-array5-static: static glibc development files unavailable");
        return;
    }
    let t = TestDir::new();
    let main = compile(&t, "main.o", &["check_argv"]);
    let exe = link(&t, "tst-array5-static", &[&main], &["-static", "-no-pie"]);
    check(&exe, "preinit array in executable: tst-array5-static\ninit array in executable: tst-array5-static\n");
}
