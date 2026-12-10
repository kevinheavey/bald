use std::fs;

use bald_test_support_pe::pe::{has, mingw_tool, readobj, run};

use super::support::{Case, GNU, gnu_tools, windows_cases};

#[test]
fn raw_dylib_whitespace() {
    if !gnu_tools() || !has("llvm-readobj") {
        eprintln!("requires llvm-readobj");
        return;
    }
    let dlltool = mingw_tool("x86_64", "dlltool");
    if !has(&dlltool) {
        eprintln!("requires {dlltool}");
        return;
    }
    let case = Case::new(GNU);
    fs::create_dir(case.path("path with spaces")).unwrap();
    case.source(
        "main.rs",
        r#"
#[link(name = "bcryptprimitives", kind = "raw-dylib")]
extern "system" { fn ProcessPrng(data: *mut u8, len: usize) -> i32; }

fn main() {
    let mut byte = 0u8;
    assert_ne!(unsafe { ProcessPrng(&mut byte, 1) }, 0);
}
"#,
    );
    run(case
        .gnu_rustc("main.rs")
        .args(["--out-dir", "path with spaces", &format!("-Cdlltool={dlltool}")])
        .env("TMP", case.path("path with spaces"))
        .env("TMPDIR", case.path("path with spaces")));
    let imports = readobj(&["--coff-imports"], &case.path("path with spaces/main.exe"));
    assert!(imports.contains("Name: bcryptprimitives.dll") && imports.contains("Symbol: ProcessPrng "), "{imports}");
}

#[test]
fn raw_dylib_inline_cross_dylib() {
    if !has("llvm-readobj") {
        eprintln!("requires llvm-readobj");
        return;
    }
    for case in windows_cases() {
        if case.target == GNU && !has(&mingw_tool("x86_64", "dlltool")) {
            eprintln!("requires a MinGW dlltool for the GNU lane");
            continue;
        }
        case.source(
            "raw.rs",
            r#"
#[link(name = "extern_1", kind = "raw-dylib")]
extern "C" { fn extern_fn_1(); fn extern_fn_2(); }

#[inline]
pub fn inline_library_function() {
    unsafe { extern_fn_1(); extern_fn_2(); }
}
#[inline(never)]
pub fn library_function() { unsafe { extern_fn_2(); } }
"#,
        );
        case.rust_dll("raw.rs", "dylib", "raw", &["-Cprefer-dynamic", "-Copt-level=2"]);
        case.source(
            "wrapper.rs",
            r#"
extern crate raw;

#[inline]
pub fn inline_library_function_calls_inline() { raw::inline_library_function(); }
"#,
        );
        case.rust_dll("wrapper.rs", "dylib", "wrapper", &["-Cprefer-dynamic", "-Copt-level=2"]);
        case.source(
            "driver.rs",
            r#"
extern crate raw;
extern crate wrapper;

#[link(name = "extern_2", kind = "raw-dylib")]
extern "C" { fn extern_fn_2(); }

fn main() {
    raw::inline_library_function();
    raw::library_function();
    wrapper::inline_library_function_calls_inline();
    unsafe { extern_fn_2(); }
}
"#,
        );
        run(case.link_rustc("driver.rs").args(["-Cprefer-dynamic", "-Copt-level=2", "-o", "driver.exe"]));
        let imports = readobj(&["--coff-imports"], &case.path("driver.exe"));
        assert!(!imports.contains("inline_library_function"), "{imports}");
        assert!(
            imports.lines().any(|line| {
                let line = line.trim();
                line.starts_with("Symbol: ") && line.contains("library_function")
            }),
            "{imports}"
        );
        assert!(imports.contains("Name: extern_1.dll") && imports.contains("Name: extern_2.dll"), "{imports}");
        case.source(
            "extern_1.rs",
            r#"
#[no_mangle]
pub extern "C" fn extern_fn_1() { println!("extern_fn_1"); }
#[no_mangle]
pub extern "C" fn extern_fn_2() { println!("extern_fn_2 in extern_1"); }
"#,
        );
        case.source(
            "extern_2.rs",
            r#"
#[no_mangle]
pub extern "C" fn extern_fn_2() { println!("extern_fn_2 in extern_2"); }
"#,
        );
        case.rust_dll("extern_1.rs", "cdylib", "extern_1", &[]);
        case.rust_dll("extern_2.rs", "cdylib", "extern_2", &[]);
        case.stage_std_dll();
        if let Some(output) = case.execute("driver.exe", &[], 0) {
            assert_eq!(
                output,
                "extern_fn_1
extern_fn_2 in extern_2
extern_fn_2 in extern_1
extern_fn_1
extern_fn_2 in extern_2
extern_fn_2 in extern_2
"
            );
        }
    }
}
