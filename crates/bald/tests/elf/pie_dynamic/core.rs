#![cfg(not(windows))]

use bald_test_support_base::elf_core::{TestDir, elf_x86_64_host, run};
use bald_test_support_base::elf_libc::{bald_as_ld, ctor_dtor_program, glibc_static_available, link_via_gcc};
use bald_test_support_drivers::CheckedCommand;
use bald_test_support_drivers::write_fixture;
use bald_test_support_dynamic::driver::with_bald;
use bald_test_support_dynamic::prerequisites::glibc_host;
use bald_test_support_host_tools::skip_unless;
use std::process::Command;

#[test]
fn dynamic_cxx_exceptions_shared_libstdcxx() {
    skip_unless!(glibc_host());
    let t = TestDir::new();
    let src = write_fixture(
        t.path("exc.cpp"),
        r#"
#include <stdexcept>
#include <cstdio>
int main() {
    try { throw std::runtime_error("dyn"); }
    catch (const std::exception &e) { puts(e.what()); return 21; }
    return 1;
}
"#,
    );
    let exe = t.path("exc.out");
    with_bald("g++", &t).args(["-no-pie", "-o"]).arg(&exe).arg(&src).checked_output();
    let res = run(&exe);
    assert_eq!(String::from_utf8_lossy(&res.stdout), "dyn\n");
    assert_eq!(res.status.code(), Some(21));
}

#[test]
fn pie_default_gcc_link_and_aslr() {
    // A default gcc link is an ET_DYN PIE whose addresses vary under ASLR.
    skip_unless!(glibc_host());
    let t = TestDir::new();
    let src = write_fixture(
        t.path("aslr.c"),
        r#"
#include <stdio.h>
int global_var = 42;
int main(void) { printf("%p %d\n", (void *)&global_var, global_var); return 7; }
"#,
    );
    let exe = t.path("aslr.out");
    with_bald("gcc", &t).arg("-o").arg(&exe).arg(&src).checked_output();

    // ET_DYN (type 3).
    let bytes = std::fs::read(&exe).unwrap();
    assert_eq!(u16::from_le_bytes([bytes[16], bytes[17]]), 3, "not ET_DYN");

    let r1 = run(&exe);
    let r2 = run(&exe);
    assert_eq!(r1.status.code(), Some(7));
    assert_eq!(r2.status.code(), Some(7));
    let a1 = String::from_utf8_lossy(&r1.stdout);
    let a2 = String::from_utf8_lossy(&r2.stdout);
    assert!(a1.ends_with(" 42\n"), "global value wrong: {a1}");
    assert_ne!(a1, a2, "address identical across runs — ASLR/relocation broken");
}

#[test]
fn pie_cxx_exceptions_and_data() {
    skip_unless!(glibc_host());
    let t = TestDir::new();
    let src = write_fixture(
        t.path("p.cpp"),
        r#"
#include <stdexcept>
#include <cstdio>
static const char *table[] = {"a", "b", "caught"};   /* pointers need RELATIVE */
int main() {
    try { throw std::runtime_error(table[2]); }
    catch (const std::exception &e) { printf("%s\n", e.what()); return 24; }
    return 1;
}
"#,
    );
    let exe = t.path("p.out");
    with_bald("g++", &t).arg("-o").arg(&exe).arg(&src).checked_output();
    let res = run(&exe);
    assert_eq!(String::from_utf8_lossy(&res.stdout), "caught\n");
    assert_eq!(res.status.code(), Some(24));
}

#[test]
fn pie_rust_program() {
    skip_unless!(elf_x86_64_host(), "skipping: host cannot assemble/run x86-64 Linux ELF");
    if !glibc_static_available() || Command::new("rustc").arg("--version").output().is_err() {
        eprintln!("skipping: glibc or rustc not available");
        return;
    }
    let t = TestDir::new();
    let src = write_fixture(
        t.path("hi.rs"),
        r#"
fn main() {
    let v: Vec<String> = (1..=3).map(|i| format!("r{i}")).collect();
    println!("{}", v.join("-"));
    let r = std::panic::catch_unwind(|| panic!("boom"));
    std::process::exit(if r.is_err() { 19 } else { 1 });
}
"#,
    );
    let exe = t.path("hi.out");
    let bdir = bald_as_ld(&t);
    Command::new("rustc")
        .arg("-C")
        .arg(format!("link-arg=-B{}", bdir.display()))
        .arg("-o")
        .arg(&exe)
        .arg(&src)
        .checked_output();
    let res = run(&exe);
    assert_eq!(String::from_utf8_lossy(&res.stdout), "r1-r2-r3\n");
    assert_eq!(res.status.code(), Some(19));
}

#[test]
fn constructors_run_in_dynamic_executable() {
    // The dynamic loader runs constructors from DT_INIT_ARRAY.
    check_constructors(&["-no-pie"]);
}

#[test]
fn constructors_run_in_pie() {
    // PIE .init_array pointers also need R_X86_64_RELATIVE.
    check_constructors(&[]);
}

fn check_constructors(flags: &[&str]) {
    skip_unless!(glibc_host());
    let t = TestDir::new();
    let exe = link_via_gcc(&t, "cd.c", ctor_dtor_program(), flags);
    let res = run(&exe);
    assert_eq!(String::from_utf8_lossy(&res.stdout), "state=55\n");
    assert_eq!(String::from_utf8_lossy(&res.stderr), "dtor ran\n");
    assert_eq!(res.status.code(), Some(0));
}

#[test]
fn cxx_static_initializer_runs_pie() {
    // The everyday case: a C++ global object whose constructor has a side
    // effect, linked as a default PIE.
    skip_unless!(glibc_host());
    let t = TestDir::new();
    let src = write_fixture(
        t.path("g.cpp"),
        r#"
#include <cstdio>
struct G { int v; G() { v = 88; } ~G() { fputs("gone\n", stderr); } };
static G g;
int main() { printf("v=%d\n", g.v); return g.v == 88 ? 0 : 1; }
"#,
    );
    let exe = t.path("g.out");
    with_bald("g++", &t).arg("-o").arg(&exe).arg(&src).checked_output();
    let res = run(&exe);
    assert_eq!(String::from_utf8_lossy(&res.stdout), "v=88\n");
    assert_eq!(res.status.code(), Some(0));
}

/// A section aligned beyond the page keeps its alignment at run time: its
/// PT_LOAD's p_align says so, as in lld, and the segment's file offset is
/// congruent to its address modulo it (which `-z noseparate-code`, sharing
/// file pages between segments, would otherwise break).
#[test]
fn over_page_aligned_data_stays_aligned_in_pie_and_shared_library() {
    skip_unless!(glibc_host());
    let t = TestDir::new();
    let lib = write_fixture(
        t.path("big.c"),
        "_Alignas(1 << 20) char big[16] = {1};\n\
         long misalign(void) { return (long)big & ((1 << 20) - 1); }\n",
    );
    let main = t.path("main.c");
    std::fs::write(&main, "long misalign(void);\nint main(void) { return misalign() != 0; }\n").unwrap();
    let load_aligns = |image: &std::path::Path| -> Vec<String> {
        let out = Command::new("readelf").arg("-lW").arg(image).output().unwrap();
        String::from_utf8_lossy(&out.stdout)
            .lines()
            .filter(|line| line.trim_start().starts_with("LOAD"))
            .map(|line| line.split_whitespace().last().unwrap().to_string())
            .collect()
    };
    for (name, extra) in [("pie", &[][..]), ("pie-shared-pages", &["-Wl,-z,noseparate-code"][..])] {
        let exe = t.path(name);
        with_bald("gcc", &t)
            .args(["-O1", "-fPIE", "-pie", "-o"])
            .arg(&exe)
            .args([&main, &lib])
            .args(extra)
            .checked_as("link");
        assert!(load_aligns(&exe).iter().any(|align| align == "0x100000"));
        for _ in 0..4 {
            assert!(run(&exe).status.success(), "{name}: `big` is misaligned");
        }
    }
    let so = t.path("libbig.so");
    with_bald("gcc", &t).args(["-O1", "-fPIC", "-shared", "-o"]).arg(&so).arg(&lib).checked_as("link");
    assert!(load_aligns(&so).iter().any(|align| align == "0x100000"));
    let user = t.path("user");
    with_bald("gcc", &t)
        .arg("-o")
        .arg(&user)
        .arg(&main)
        .arg(&so)
        .arg(format!("-Wl,-rpath,{}", t.dir.path().display()))
        .checked_as("link");
    for _ in 0..4 {
        assert!(run(&user).status.success(), "shared: `big` is misaligned");
    }
}
