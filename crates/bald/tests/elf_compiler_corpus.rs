#![cfg(all(target_os = "linux", target_arch = "x86_64"))]
//! Small standalone reproductions of linker behavior exercised by the GCC
//! testsuite. Keep the compiler-generated inputs and check the resulting ELF
//! or program directly, without a reference linker or upstream checkout.

use bald_test_support_base::{
    elf_core::{TestDir, output_ok},
    elf_libc::bald_as_ld,
    elf_tools::{available, readelf_stdout},
};
use bald_test_support_elf::elf_harness::{driver, write_file};
use std::process::Command;

fn gcc_lto(t: &TestDir, args: &[&str]) {
    output_ok(
        driver(t, "gcc")
            .current_dir(t.dir.path())
            .env("BALD_CACHE", "0")
            .args(["-O2", "-flto", "-fno-fat-lto-objects", "-Wl,--no-fork"])
            .args(args),
        "GCC LTO with Bald in GNU mode",
    );
}

// g++.dg/lto/pr69589: -rdynamic passes -E to the relocatable link.
// The output must still work as an input to a subsequent LTO link.
#[test]
fn gcc_lto_relocatable_export_dynamic() {
    if !available("gcc") {
        eprintln!("skipping: gcc unavailable");
        return;
    }
    let t = TestDir::new();
    write_file(&t, "answer.c", "int answer(void) { return 42; }");
    write_file(&t, "main.c", "int answer(void); int main(void) { return answer() != 42; }");
    gcc_lto(&t, &["-rdynamic", "-r", "-nostdlib", "-no-pie", "answer.c", "main.c", "-o", "combined.o"]);
    gcc_lto(&t, &["combined.o", "-o", "app"]);
    output_ok(&mut Command::new(t.path("app")), "run after partial LTO link");
}

fn check_stack(source: &str, flags: &[&str]) {
    if !available("gcc") {
        eprintln!("skipping: gcc unavailable");
        return;
    }
    let t = TestDir::new();
    write_file(&t, "main.c", source);
    let mut args = flags.to_vec();
    args.extend(["main.c", "-o", "app"]);
    gcc_lto(&t, &args);
    // Only inspect the segment. These fixtures never need to run.
    let headers = readelf_stdout(&["-lW"], &t.path("app"));
    assert!(headers.lines().any(|line| line.contains("GNU_STACK") && line.contains("RWE")), "{headers}");
}

// gcc.dg/lto/pr94157: the final assembler option requests an executable stack.
#[test]
fn gcc_lto_assembler_stack_request() {
    check_stack("int main(void) { return 0; }", &["-Wa,--noexecstack", "-Wa,--execstack"]);
}

// gcc.dg/pr34457: taking a nested function's address makes GCC generate a
// trampoline. A volatile pointer keeps the indirect call through LTO.
#[test]
fn gcc_lto_trampoline_stack_request() {
    check_stack(
        r#"
        int main(int argc, char **argv) {
            int capture(void) { return argc; }
            int (*volatile callback)(void) = capture;
            return callback();
        }
        "#,
        &["-std=gnu17"],
    );
}

// g++.dg/compat/eh/ctor1 (PR 411): unwind a member when its enclosing
// destructor throws. The archive must provide both the throw and the cleanup.
#[test]
fn cxx_throwing_destructor_archive_gc() {
    if !available("g++") || !available("ar") {
        eprintln!("skipping: g++ and ar required");
        return;
    }
    let mut t = TestDir::new();
    write_file(
        &t,
        "types.h",
        r#"
        extern int cleaned;
        struct Member { ~Member(); };
        struct Owner { Member member; ~Owner() noexcept(false); };
    "#,
    );
    let flags = ["-O2", "-std=c++17", "-fPIE", "-ffunction-sections", "-fdata-sections"];
    let cleanup = t.obj("cleanup.cc", "#include \"types.h\"\nint cleaned; Member::~Member() { ++cleaned; }", &flags);
    let thrower = t.obj("throw.cc", "#include \"types.h\"\nOwner::~Owner() noexcept(false) { throw 42; }", &flags);
    t.archive("libowner.a", &[&cleanup, &thrower], "rcs");
    t.compile(
        "main.cc",
        r#"
        #include "types.h"
        int main() {
            try { Owner owner; }
            catch (int value) { return value != 42 || cleaned != 1; }
            return 1;
        }
    "#,
        &flags,
    );
    output_ok(
        Command::new("g++")
            .arg(format!("-B{}", bald_as_ld(&t).display()))
            .current_dir(t.dir.path())
            .env("BALD_CACHE", "0")
            .args(["-fuse-ld=lld", "-pie", "-Wl,--no-fork,--gc-sections", "main.o", "libowner.a", "-o", "app"]),
        "C++ exception link",
    );
    output_ok(&mut Command::new(t.path("app")), "C++ exception cleanup");
}
