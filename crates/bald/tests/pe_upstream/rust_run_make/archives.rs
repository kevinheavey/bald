use std::fs;

use bald_test_support_pe::pe::{has, run, run_err};

use super::support::{Case, MSVC, NO_CORE, has_target};

const ENTRY: &[&str] = &[
    "--crate-type=bin",
    "-Cpanic=abort",
    "-Clink-arg=/nodefaultlib",
    "-Clink-arg=/entry:entry",
    "-Clink-arg=/subsystem:console",
];

const NO_STD_ENTRY: &str = r#"
#![no_std]
#![no_main]
#[panic_handler]
fn panic(_: &core::panic::PanicInfo<'_>) -> ! { loop { core::hint::spin_loop(); } }
"#;

#[test]
fn archive_duplicate_names() {
    if !has_target(MSVC) || !has("clang") || !has("llvm-ar") {
        eprintln!("skipping: requires {MSVC}, clang and llvm-ar");
        return;
    }
    let case = Case::new(MSVC);
    for (dir, name, value) in [("a", "foo", 19), ("b", "bar", 23)] {
        fs::create_dir(case.path(dir)).unwrap();
        case.temp.cc(&format!("{dir}/same.c"), &format!("int {name}(void) {{ return {value}; }}"));
    }
    case.temp.llvm_ar("libnative.a", &[&case.path("a/same.obj"), &case.path("b/same.obj")]);
    case.source(
        "wrapper.rs",
        r#"
#![no_std]
#[link(name = "native", kind = "static")]
extern "C" { fn foo() -> i32; fn bar() -> i32; }
pub fn sum() -> i32 { unsafe { foo() + bar() } }
"#,
    );
    run(case.rustc("wrapper.rs").args(["--crate-type=rlib", "-Copt-level=1"]));
    fs::remove_file(case.path("libnative.a")).unwrap();
    let members = run(std::process::Command::new("llvm-ar").args(["t"]).arg(case.path("libwrapper.rlib")));
    assert_eq!(members.lines().filter(|name| *name == "same.obj").count(), 2, "{members}");
    case.source(
        "consumer.rs",
        &format!(
            r#"{NO_STD_ENTRY}
extern crate wrapper;
#[no_mangle]
pub extern "C" fn entry() -> i32 {{ wrapper::sum() }}
"#
        ),
    );
    run(case.msvc_rustc("consumer.rs").args(ENTRY).args(["-Copt-level=1", "-o", "consumer.exe"]));
    case.execute("consumer.exe", &[], 42);
}

fn static_library(case: &Case, output: &str) {
    case.source(
        "native.rs",
        &format!(
            r#"{NO_CORE}
#[no_mangle]
pub extern "C" fn from_native() -> i32 {{ 42 }}
"#
        ),
    );
    run(case.rustc("native.rs").env("RUSTC_BOOTSTRAP", "1").args([
        "--crate-type=staticlib",
        "-Cpanic=abort",
        "-o",
        output,
    ]));
}

fn native_consumer(case: &Case) {
    case.source(
        "consumer.rs",
        &format!(
            r#"{NO_STD_ENTRY}
extern "C" {{ fn from_native() -> i32; }}
#[no_mangle]
pub extern "C" fn entry() -> i32 {{ unsafe {{ from_native() }} }}
"#
        ),
    );
}

#[test]
fn native_lib_alt_naming() {
    if !has_target(MSVC) {
        eprintln!("skipping: requires {MSVC}");
        return;
    }
    let case = Case::new(MSVC);
    static_library(&case, "libnative.a");
    case.source(
        "wrapper.rs",
        r#"
#![no_std]
extern "C" { fn from_native() -> i32; }
pub fn call_native() -> i32 { unsafe { from_native() } }
"#,
    );
    run(case.rustc("wrapper.rs").args(["--crate-type=rlib", "-lstatic=native"]));
    native_consumer(&case);
    run(case.msvc_rustc("consumer.rs").args(ENTRY).args(["-lstatic=native", "-o", "consumer.exe"]));
    case.execute("consumer.exe", &[], 42);
}

#[test]
fn native_link_modifier_verbatim_linker() {
    if !has_target(MSVC) {
        eprintln!("skipping: requires {MSVC}");
        return;
    }
    let case = Case::new(MSVC);
    static_library(&case, "local_some_strange_name.ext");
    native_consumer(&case);
    run(case.msvc_rustc("consumer.rs").args(ENTRY).args([
        "-lstatic:+verbatim=local_some_strange_name.ext",
        "-o",
        "consumer.exe",
    ]));
    case.execute("consumer.exe", &[], 42);

    for name in ["libnative.a", "native.a", "native.lib"] {
        fs::copy(case.path("local_some_strange_name.ext"), case.path(name)).unwrap();
    }
    let error =
        run_err(case.msvc_rustc("consumer.rs").args(ENTRY).args(["-lstatic:+verbatim=native", "-o", "missing.exe"]));
    assert!(error.contains("native"), "{error}");
    assert!(!case.path("missing.exe").exists());
}

#[test]
fn native_link_modifier_verbatim_rustc() {
    if !has_target(MSVC) {
        eprintln!("skipping: requires {MSVC}");
        return;
    }
    let case = Case::new(MSVC);
    let exact = "upstream_some_strange_name.ext";
    static_library(&case, exact);
    case.source(
        "wrapper.rs",
        r#"
#![no_std]
extern "C" { fn from_native() -> i32; }
pub fn call_native() -> i32 { unsafe { from_native() } }
"#,
    );
    run(case.rustc("wrapper.rs").arg("--crate-type=rlib").arg(format!("-lstatic:+verbatim={exact}")));
    for file in ["libnative.a", "native.a", "native.lib"] {
        fs::copy(case.path(exact), case.path(file)).unwrap();
    }
    let error = run_err(case.rustc("wrapper.rs").args([
        "--crate-type=rlib",
        "-lstatic:+verbatim=native",
        "-o",
        "missing.rlib",
    ]));
    assert!(error.contains("native"), "{error}");
    assert!(!case.path("missing.rlib").exists());
    fs::remove_file(case.path(exact)).unwrap();

    case.source(
        "consumer.rs",
        &format!(
            r#"{NO_STD_ENTRY}
extern crate wrapper;
#[no_mangle]
pub extern "C" fn entry() -> i32 {{ wrapper::call_native() }}
"#
        ),
    );
    run(case.msvc_rustc("consumer.rs").args(ENTRY).args(["-o", "consumer.exe"]));
    case.execute("consumer.exe", &[], 42);
}
