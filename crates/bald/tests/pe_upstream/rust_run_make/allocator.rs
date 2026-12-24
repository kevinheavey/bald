use std::fs;

use bald_test_support_pe::pe::{run, run_err};

use super::support::{Case, MSVC, NO_CORE, has_target, target_libdir};

#[test]
fn no_alloc_shim() {
    if !has_target(MSVC) {
        eprintln!("skipping: requires {MSVC}");
        return;
    }
    let case = Case::new(MSVC);
    case.source("allocator.rs", FIXTURE);
    let libdir = target_libdir(MSVC);
    let libraries: Vec<_> = ["liballoc-", "libcore-", "libcompiler_builtins-"]
        .into_iter()
        .map(|prefix| {
            let mut matches = fs::read_dir(&libdir).unwrap().map(|entry| entry.unwrap().path()).filter(|path| {
                path.extension().is_some_and(|ext| ext == "rlib")
                    && path.file_name().unwrap().to_string_lossy().starts_with(prefix)
            });
            let library = matches.next().unwrap_or_else(|| panic!("missing {prefix} in {libdir:?}"));
            assert!(matches.next().is_none(), "ambiguous {prefix} in {libdir:?}");
            library
        })
        .collect();
    for (configuration, object) in [("provide_shim", "with_shim.obj"), ("missing_shim", "without_shim.obj")] {
        run(case.rustc("allocator.rs").env("RUSTC_BOOTSTRAP", "1").args([
            "-Cpanic=abort",
            "-O",
            "--emit=obj",
            "--cfg",
            configuration,
            "-o",
            object,
        ]));
    }
    // Alloc's prebuilt unwind tables reference the MSVC personality even
    // when the fixture exits normally without unwinding.
    case.source(
        "personality.rs",
        &format!(
            r#"{NO_CORE}
#[no_mangle]
pub extern "C" fn __CxxFrameHandler3() -> i32 {{ 1 }}
"#
        ),
    );
    run(case.rustc("personality.rs").env("RUSTC_BOOTSTRAP", "1").args([
        "--crate-type=lib",
        "--emit=obj",
        "-Cpanic=abort",
        "-o",
        "personality.obj",
    ]));
    let objects = [("with_shim.obj", "with_shim.exe", true), ("without_shim.obj", "without_shim.exe", false)];
    for (obj, exe, should_link) in objects {
        let mut link = case.msvc_link();
        link.args(["/nodefaultlib", "/entry:main", "/subsystem:console"])
            .arg(format!("/out:{exe}"))
            .args([obj, "personality.obj"])
            .args(&libraries);
        if should_link {
            run(&mut link);
            case.execute(exe, &[], 0);
        } else {
            let error = run_err(&mut link);
            assert!(error.contains("__rust_no_alloc_shim_is_unstable"), "{error}");
        }
    }

    if cfg!(all(windows, target_env = "msvc")) || std::env::var_os("LIB").is_some() {
        // Ask rustc to locate the MSVC SDK, then link the separately emitted object as a C main.
        case.source("crt.rs", &format!("#![no_main]\n{NO_CORE}"));
        for (obj, exe, should_link) in objects {
            let mut link = case.msvc_rustc("crt.rs");
            link.env("RUSTC_BOOTSTRAP", "1")
                .args([
                    "-Cpanic=abort",
                    "-Clink-arg=/subsystem:console",
                    "-Clink-arg=/defaultlib:msvcrt",
                    "-Clink-arg=/defaultlib:vcruntime",
                    "-o",
                    exe,
                ])
                .arg(format!("-Clink-arg={obj}"));
            for library in &libraries {
                link.arg(format!("-Clink-arg={}", library.display()));
            }
            if should_link {
                run(&mut link);
                case.execute(exe, &[], 0);
            } else {
                let error = run_err(&mut link);
                assert!(error.contains("__rust_no_alloc_shim_is_unstable"), "{error}");
            }
        }
    }
}

const FIXTURE: &str = r#"
#![feature(lang_items, rustc_attrs)]
#![allow(internal_features)]
#![no_std]
#![no_main]

extern crate alloc;
use alloc::alloc::{GlobalAlloc, Layout};

#[panic_handler]
fn panic(_: &core::panic::PanicInfo<'_>) -> ! { loop { core::hint::spin_loop(); } }

#[lang = "eh_personality"]
extern "C" fn rust_eh_personality() {}

struct Alloc;
unsafe impl GlobalAlloc for Alloc {
    unsafe fn alloc(&self, _: Layout) -> *mut u8 { core::ptr::null_mut() }
    unsafe fn dealloc(&self, _: *mut u8, _: Layout) {}
}

#[global_allocator]
static ALLOC: Alloc = Alloc;

#[cfg(provide_shim)]
#[rustc_std_internal_symbol]
fn __rust_no_alloc_shim_is_unstable_v2() {}

#[no_mangle]
extern "C" fn main(_: i32, _: *const *const i8) -> i32 {
    let p = unsafe { alloc::alloc::alloc(Layout::new::<u8>()) };
    if p.is_null() { 0 } else { 1 }
}
"#;
