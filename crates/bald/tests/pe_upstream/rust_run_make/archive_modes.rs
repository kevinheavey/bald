use std::fs;
use std::process::Command;

use bald_test_support_pe::pe::{has, run, run_err};

use super::support::{Case, MSVC, windows_cases};

#[test]
fn native_link_modifier_bundle() {
    if !has("clang") || !has("llvm-ar") || !has("llvm-nm") {
        eprintln!("skipping: requires clang, llvm-ar and llvm-nm");
        return;
    }
    for case in windows_cases() {
        let obj = case.temp.cc_target(case.target, "native.c", "int native_func(void) { return 42; }");
        let native = case.temp.llvm_ar("liboriginal.a", &[&obj]);
        for (name, modifier, bundled) in [("bundled", "+bundle", true), ("deferred", "-bundle", false)] {
            case.source(
                &format!("{name}.rs"),
                &format!(
                    r#"
#[link(name = "original", kind = "static", modifiers = "{modifier}")]
extern "C" {{ fn native_func() -> i32; }}
#[no_mangle]
pub extern "C" fn rust_func() -> i32 {{ unsafe {{ native_func() }} }}
"#
                ),
            );
            run(case.rustc(&format!("{name}.rs")).arg("--crate-type=rlib,staticlib"));
            let staticlib = if case.target == MSVC { format!("{name}.lib") } else { format!("lib{name}.a") };
            for archive in [format!("lib{name}.rlib"), staticlib] {
                let symbols = run(Command::new("llvm-nm").arg(case.path(&archive)));
                assert!(symbol_line(&symbols, "U", "native_func"), "{symbols}");
                assert_eq!(symbol_line(&symbols, "T", "native_func"), bundled, "{symbols}");
            }

            case.source(
                "consumer.rs",
                &format!("extern crate {name}; fn main() {{ assert_eq!({name}::rust_func(), 42); }}"),
            );
            let hidden = case.path("hidden.a");
            fs::rename(&native, &hidden).unwrap();
            if bundled {
                run(case.link_rustc("consumer.rs").args(["-o", "consumer.exe"]));
            } else {
                let err = run_err(case.link_rustc("consumer.rs").args(["-o", "consumer.exe"]));
                assert!(err.contains("original"), "{err}");
            }
            fs::rename(hidden, &native).unwrap();
            if !bundled {
                run(case.link_rustc("consumer.rs").args(["-o", "consumer.exe"]));
            }
            case.execute("consumer.exe", &[], 0);
        }
    }
}

fn symbol_line(symbols: &str, kind: &str, name: &str) -> bool {
    symbols.lines().any(|line| {
        let mut fields = line.split_ascii_whitespace().rev();
        fields.next() == Some(name) && fields.next() == Some(kind)
    })
}

#[test]
fn rlib_format_packed_bundled_libs() {
    if !has("clang") || !has("llvm-ar") || !has("llvm-nm") {
        eprintln!("skipping: requires clang, llvm-ar and llvm-nm");
        return;
    }
    for case in windows_cases() {
        let mut libraries = Vec::new();
        for idx in 1..=3 {
            let obj = case.temp.cc_target(
                case.target,
                &format!("object{idx}.c"),
                &format!("int native_f{idx}(void) {{ return {idx}; }}"),
            );
            libraries.push(case.temp.llvm_ar(&format!("libnative_dep_{idx}.a"), &[&obj]));
        }
        case.source(
            "up.rs",
            r#"
#[link(name = "native_dep_2", kind = "static")]
extern "C" { fn native_f2() -> i32; }
#[link(name = "native_dep_3", kind = "static")]
extern "C" { fn native_f3() -> i32; }
pub fn check() { unsafe { assert_eq!(native_f2(), 2); assert_eq!(native_f3(), 3); } }
"#,
        );
        case.source(
            "local.rs",
            r#"
extern crate up;
#[link(name = "native_dep_1", kind = "static")]
extern "C" { fn native_f1() -> i32; }
pub fn check() { unsafe { assert_eq!(native_f1(), 1); } up::check(); }
"#,
        );
        let scope = [("up.rs", "libup.rlib", &[2, 3][..]), ("local.rs", "liblocal.rlib", &[1][..])];
        for (source, archive, members) in scope {
            run(case.rustc(source).env("RUSTC_BOOTSTRAP", "1").args(["--crate-type=rlib", "-Zpacked-bundled-libs"]));
            let names = run(Command::new("llvm-ar").arg("t").arg(case.path(archive)));
            let symbols = run(Command::new("llvm-nm").arg(case.path(archive)));
            for idx in members {
                assert!(names.lines().any(|line| line == format!("libnative_dep_{idx}.a")), "{names}");
                assert!(symbol_line(&symbols, "U", &format!("native_f{idx}")), "{symbols}");
            }
        }
        for library in libraries {
            fs::remove_file(library).unwrap();
        }
        case.source("main.rs", "extern crate local; fn main() { local::check(); }");
        let args = run(case.link_rustc("main.rs").env("RUSTC_BOOTSTRAP", "1").args([
            "-Zpacked-bundled-libs",
            "--print=link-args",
            "-o",
            "main.exe",
        ]));
        let first = args.find("native_dep_1").unwrap();
        let second = args.find("native_dep_2").unwrap();
        let third = args.find("native_dep_3").unwrap();
        assert!(first < second && second < third, "{args}");
        case.execute("main.exe", &[], 0);
    }
}

#[test]
fn linkage_attr_on_static() {
    use super::support::{NO_CORE, has_target};

    if !has_target(MSVC) || !has("clang") || !has("llvm-ar") {
        eprintln!("skipping: requires {MSVC}, clang and llvm-ar");
        return;
    }
    let case = Case::new(MSVC);
    let member = case.temp.cc("native.c", "extern int BAZ; int what(void) { return BAZ; }");
    case.temp.llvm_ar("libfoo.a", &[&member]);
    case.source(
        "main.rs",
        &format!(
            r#"#![no_main]
#![feature(linkage)]
{NO_CORE}
#[lang = "sync"]
pub trait Sync {{}}
impl Sync for i32 {{}}
#[no_mangle]
#[linkage = "weak"]
static BAZ: i32 = 21;

#[link(name = "foo", kind = "static")]
extern "C" {{ fn what() -> i32; }}
#[no_mangle]
pub extern "C" fn entry() -> i32 {{ unsafe {{ what() }} }}
"#
        ),
    );
    run(case.msvc_rustc("main.rs").env("RUSTC_BOOTSTRAP", "1").args([
        "-Cpanic=abort",
        "-Clink-arg=/entry:entry",
        "-Clink-arg=/subsystem:console",
        "-Clink-arg=/nodefaultlib",
        "-o",
        "main.exe",
    ]));
    case.execute("main.exe", &[], 21);
}
