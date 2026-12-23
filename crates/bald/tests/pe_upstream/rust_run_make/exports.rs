use bald_test_support_pe::pe::{has, readobj, run};

use super::support::{Case, MSVC, NO_CORE, windows_cases};

#[test]
fn dll_weak_definition() {
    if !has("llvm-readobj") {
        eprintln!("skipping: requires llvm-readobj");
        return;
    }
    let case = Case::new(MSVC);
    case.source(
        "weak.rs",
        &format!(
            r#"#![feature(linkage)]
{NO_CORE}
#[lang = "sync"]
pub trait Sync {{}}
impl Sync for u8 {{}}

#[linkage = "weak"]
#[no_mangle]
pub extern "C" fn weak_function() {{}}
#[linkage = "weak"]
#[no_mangle]
pub static WEAK_STATIC: u8 = 42;
"#
        ),
    );
    let options =
        ["--crate-type=cdylib", "-Cpanic=abort", "-Clink-arg=/noentry", "-Clink-arg=/nodefaultlib", "-o", "weak.dll"];
    run(case.msvc_rustc("weak.rs").env("RUSTC_BOOTSTRAP", "1").args(options));
    assert_weak_exports(&case);
    if cfg!(windows) {
        run(case.rustc("weak.rs").env("RUSTC_BOOTSTRAP", "1").args(options).arg("-Clinker=link.exe"));
        assert_weak_exports(&case);
    }
}

fn assert_weak_exports(case: &Case) {
    let names = exports(case, "weak.dll");
    assert!(names.iter().any(|name| name == "weak_function"), "{names:?}");
    assert!(names.iter().any(|name| name == "WEAK_STATIC"), "{names:?}");
}

#[test]
fn symbol_visibility() {
    if !has("llvm-readobj") {
        eprintln!("skipping: requires llvm-readobj");
        return;
    }
    for case in windows_cases() {
        for (file, fixture) in [
            ("an_rlib.rs", include_str!("fixtures/symbol-visibility/an_rlib.rs")),
            ("a_cdylib.rs", include_str!("fixtures/symbol-visibility/a_cdylib.rs")),
            ("a_rust_dylib.rs", include_str!("fixtures/symbol-visibility/a_rust_dylib.rs")),
            ("an_executable.rs", include_str!("fixtures/symbol-visibility/an_executable.rs")),
        ] {
            case.source(file, fixture);
        }
        for (option, generics) in [("-Zshare-generics=no", false), ("-Zshare-generics=yes", true)] {
            run(case.rustc("an_rlib.rs").env("RUSTC_BOOTSTRAP", "1").arg(option));
            for (source, out) in [
                ("a_cdylib.rs", "a_cdylib.dll"),
                ("a_rust_dylib.rs", "a_rust_dylib.dll"),
                ("an_executable.rs", "an_executable.exe"),
            ] {
                run(case.link_rustc(source).env("RUSTC_BOOTSTRAP", "1").args([option, "-o", out]));
            }
            check_cdylib(&case, "a_cdylib.dll");
            let dylib = exports(&case, "a_rust_dylib.dll");
            check_export(&dylib, "public_c_function_from_rust_dylib", true);
            check_export(&dylib, "public_rust_function_from_rust_dylib", true);
            check_export(&dylib, "public_c_function_from_rlib", true);
            check_export(&dylib, "public_rust_function_from_rlib", true);
            check_export(&dylib, "public_generic_function_from_rust_dylib", generics);
            check_export(&dylib, "public_generic_function_from_rlib", generics);
            if case.target == MSVC {
                let exe = exports(&case, "an_executable.exe");
                check_export(&exe, "public_c_function_from_rlib", false);
                check_export(&exe, "public_rust_function_from_exe", false);
            }
            if !generics {
                run(case.link_rustc("a_cdylib.rs").env("RUSTC_BOOTSTRAP", "1").args([
                    option,
                    "--crate-name=combined_rlib_dylib",
                    "--crate-type=rlib,cdylib",
                ]));
                check_cdylib(&case, "combined_rlib_dylib.dll");
            }
        }
    }
}

fn exports(case: &Case, image: &str) -> Vec<String> {
    readobj(&["--coff-exports"], &case.path(image))
        .lines()
        .filter_map(|line| line.trim().strip_prefix("Name: ").map(str::to_owned))
        .collect()
}

fn check_export(exports: &[String], symbol: &str, present: bool) {
    let count = exports.iter().filter(|name| name.contains(symbol)).count();
    assert_eq!(count, usize::from(present), "{symbol}: {exports:?}");
}

fn check_cdylib(case: &Case, name: &str) {
    let names = exports(case, name);
    check_export(&names, "public_c_function_from_cdylib", true);
    check_export(&names, "public_c_function_from_rlib", true);
    assert!(!names.iter().any(|name| name.starts_with("_R") || name.starts_with("_ZN")), "{names:?}");
}
