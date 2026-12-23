use std::fs;
use std::path::{Path, PathBuf};
use std::time::Duration;

use bald_test_support_pe::pe::{has, output_with_timeout, pe_command, readobj, run};

use super::support::{Case, GCC, GNU, MSVC, NO_CORE, windows_cases};

fn c_consumer(case: &Case, source: &str, imports: &[PathBuf]) {
    let obj = case.temp.cc_target(case.target, "consumer.c", source);
    if case.target == MSVC {
        run(case
            .msvc_link()
            .args(["/entry:entry", "/subsystem:console", "/nodefaultlib", "/out:consumer.exe"])
            .arg(obj)
            .args(imports));
    } else {
        run(case.gnu_driver(GCC).arg(obj).args(imports).args(["-o", "consumer.exe"]));
    }
}

fn assert_import(case: &Case, image: &str, dll: &str) {
    let imports = readobj(&["--coff-imports"], &case.path(image));
    assert!(
        imports
            .lines()
            .any(|line| { line.trim().strip_prefix("Name: ").is_some_and(|name| name.eq_ignore_ascii_case(dll)) }),
        "{imports}"
    );
}

#[test]
fn c_link_to_rust_dylib() {
    if !has("clang") || !has("llvm-readobj") {
        eprintln!("skipping: requires clang and llvm-readobj");
        return;
    }
    for case in windows_cases() {
        case.source(
            "provider.rs",
            r#"
#[no_mangle]
pub extern "C" fn from_rust() -> i32 { 42 }
"#,
        );
        case.rust_dll("provider.rs", "dylib", "provider", &[]);
        c_consumer(&case, C_CONSUMER, &[case.path(&case.import_lib_name("provider"))]);
        assert_import(&case, "consumer.exe", "provider.dll");
        case.execute("consumer.exe", &[], 0);
        fs::remove_file(case.path("provider.dll")).unwrap();
        if let Some(mut command) = pe_command(&case.path("consumer.exe")) {
            command.current_dir(case.temp.dir.path());
            let (output, timed_out) = output_with_timeout(&mut command, Duration::from_secs(60));
            assert!(!timed_out && !output.status.success(), "{output:?}");
        }
    }
}

const C_CONSUMER: &str = r#"
__declspec(dllimport) int from_rust(void);
int entry(void) { return from_rust() == 42 ? 0 : 1; }
int main(void) { return entry(); }
"#;

#[test]
fn cdylib() {
    if !has("clang") || !has("llvm-readobj") {
        eprintln!("skipping: requires clang and llvm-readobj");
        return;
    }
    for case in windows_cases() {
        case.source("dependency.rs", "pub fn value() -> i32 { 42 }");
        run(case.rustc("dependency.rs").arg("--crate-type=rlib"));
        case.source(
            "provider.rs",
            r#"
extern crate dependency;
#[no_mangle]
pub extern "C" fn from_rust() -> i32 { dependency::value() }
"#,
        );
        case.rust_dll("provider.rs", "cdylib", "provider", &[]);
        c_consumer(&case, C_CONSUMER, &[case.path(&case.import_lib_name("provider"))]);
        assert_import(&case, "consumer.exe", "provider.dll");
        case.execute("consumer.exe", &[], 0);
        fs::remove_file(case.path("provider.dll")).unwrap();
        case.rust_dll("provider.rs", "cdylib", "provider", &["-Clto"]);
        case.execute("consumer.exe", &[], 0);
    }
}

fn make_dynamic_dependency(case: &Case) -> PathBuf {
    case.source(
        "dependency.rs",
        r#"
pub fn value() -> i32 { println!("from Rust dylib"); 42 }
"#,
    );
    case.rust_dll("dependency.rs", "dylib", "dependency", &["-Cprefer-dynamic"]);
    case.stage_std_dll()
}

const LIBRARY: &str = r#"
extern crate dependency;
#[no_mangle]
pub extern "C" fn from_rust() -> i32 { dependency::value() }
"#;

#[test]
fn cdylib_dylib_linkage() {
    if !has("clang") || !has("llvm-readobj") {
        eprintln!("skipping: requires clang and llvm-readobj");
        return;
    }
    for case in windows_cases() {
        let std_dll = make_dynamic_dependency(&case);
        case.source("provider.rs", LIBRARY);
        case.rust_dll("provider.rs", "cdylib", "provider", &[]);
        let provider = case.path(&case.import_lib_name("provider"));
        let dependency = case.path(&case.import_lib_name("dependency"));
        c_consumer(&case, C_CONSUMER, &[provider, dependency, case.std_import_lib()]);
        assert_import(&case, "consumer.exe", "provider.dll");
        assert_import(&case, "provider.dll", "dependency.dll");
        assert_import(&case, "dependency.dll", std_dll.file_name().unwrap().to_str().unwrap());
        if let Some(stdout) = case.execute("consumer.exe", &[], 0) {
            assert_eq!(stdout, "from Rust dylib\n");
        }
    }
}

#[test]
fn static_dylib_by_default() {
    if !has("clang") || !has("llvm-readobj") {
        eprintln!("skipping: requires clang and llvm-readobj");
        return;
    }
    for case in windows_cases() {
        case.source("dependency.rs", "pub fn value() -> i32 { 42 }");
        case.rust_dll("dependency.rs", "rlib,dylib", "dependency", &[]);
        case.source("provider.rs", LIBRARY);
        case.rust_dll("provider.rs", "dylib", "provider", &[]);
        c_consumer(&case, C_CONSUMER, &[case.path(&case.import_lib_name("provider"))]);
        fs::remove_file(case.path("libdependency.rlib")).unwrap();
        fs::remove_file(case.path("dependency.dll")).unwrap();
        fs::remove_file(case.path(&case.import_lib_name("dependency"))).unwrap();
        let imports = readobj(&["--coff-imports"], &case.path("provider.dll")).to_ascii_lowercase();
        assert!(!imports.contains("dependency.dll") && !imports.contains("std-"), "{imports}");
        case.execute("consumer.exe", &[], 0);
    }
}

#[test]
fn staticlib_dylib_linkage() {
    if !has("clang") || !has("llvm-readobj") {
        eprintln!("skipping: requires clang and llvm-readobj");
        return;
    }
    for case in windows_cases() {
        make_dynamic_dependency(&case);
        case.source("provider.rs", LIBRARY);
        let lib = if case.target == MSVC { "provider.lib" } else { "libprovider.a" };
        let output = case
            .rustc("provider.rs")
            .env("RUSTC_BOOTSTRAP", "1")
            .args(["--crate-type=staticlib", "--print=native-static-libs", "-Zstaticlib-allow-rdylib-deps", "-o", lib])
            .output()
            .unwrap();
        let stderr = String::from_utf8(output.stderr).unwrap();
        assert!(output.status.success(), "{stderr}");
        let native = stderr.lines().find_map(|line| line.strip_prefix("note: native-static-libs: ")).unwrap();
        assert!(native.contains("dependency"), "{native}");
        let source = C_CONSUMER.replace("__declspec(dllimport) ", "");
        let obj = case.temp.cc_target(case.target, "consumer.c", &source);
        if case.target == MSVC {
            let std_lib = case.std_import_lib();
            let std_dir = std_lib.parent().unwrap();
            case.source("crt.rs", &format!("#![no_main]\n{NO_CORE}"));
            let mut command = case.msvc_rustc("crt.rs");
            command.env("RUSTC_BOOTSTRAP", "1").args([
                "-Cpanic=abort",
                "-Clink-arg=/entry:entry",
                "-Clink-arg=/subsystem:console",
                "-o",
                "consumer.exe",
            ]);
            command.arg(format!("-Clink-arg=/libpath:{}", std_dir.display()));
            command.arg(format!("-Clink-arg={}", obj.display()));
            command.arg(format!("-Clink-arg={lib}"));
            command.args(native.split_ascii_whitespace().map(|arg| format!("-Clink-arg={arg}")));
            // The staticlib's unwind tables name the C++ frame handler, which
            // upstream's cl.exe-linked consumer gets from its C runtime. With
            // std a dylib, native-static-libs lists no runtime, and this
            // consumer links none: name the library that defines it, as
            // lld-link needs too.
            command.arg("-Clink-arg=vcruntime.lib");
            run(&mut command);
        } else {
            let std_lib = case.std_import_lib();
            run(case
                .gnu_driver(GCC)
                .arg(obj)
                .arg(lib)
                .arg("-L.")
                .arg(search_path(std_lib.parent().unwrap()))
                .args(native.split_ascii_whitespace())
                .args(["-o", "consumer.exe"]));
        }
        assert_import(&case, "consumer.exe", "dependency.dll");
        if let Some(stdout) = case.execute("consumer.exe", &[], 0) {
            assert_eq!(stdout, "from Rust dylib\n");
        }
    }
}

fn search_path(path: &Path) -> std::ffi::OsString {
    let mut flag = std::ffi::OsString::from("-L");
    flag.push(path);
    flag
}

#[test]
fn cdylib_export_c_library_symbols() {
    if !has("clang") || !has("llvm-ar") || !has("llvm-readobj") {
        eprintln!("skipping: requires clang, llvm-ar and llvm-readobj");
        return;
    }
    for case in windows_cases() {
        let native = case.temp.cc_target(case.target, "native.c", "int my_function(void) { return 42; }");
        case.temp.llvm_ar("libnative.a", &[&native]);
        case.source(
            "provider.rs",
            r#"
extern "C" { fn my_function() -> i32; }
#[no_mangle]
pub extern "C" fn rust_entry() -> i32 { unsafe { my_function() } }
"#,
        );
        for (name, option, exported) in
            [("ordinary", "-lstatic=native", false), ("reexported", "-lstatic:+export-symbols=native", true)]
        {
            let mut rustc = case.link_rustc("provider.rs");
            if case.target == GNU {
                rustc.arg("-Clink-arg=-Wl,--exclude-all-symbols");
            }
            run(rustc.env("RUSTC_BOOTSTRAP", "1").args(["--crate-type=cdylib", option, "-o", &format!("{name}.dll")]));
            let exports = readobj(&["--coff-exports"], &case.path(&format!("{name}.dll")));
            assert!(exports.lines().any(|line| line.trim() == "Name: rust_entry"), "{exports}");
            assert_eq!(exports.lines().any(|line| line.trim() == "Name: my_function"), exported, "{exports}");
        }
    }
}
