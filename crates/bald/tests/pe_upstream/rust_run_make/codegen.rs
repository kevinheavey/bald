//! Rust-generated COFF archive checks.

use std::process::Command;

use bald_test_support_pe::pe::{has, run};

use super::support::{Case, GNU32, MSVC, MSVC32, NO_CORE, has_rust_1_102, has_target};

fn defined(case: &Case, archive: &str) -> String {
    run(Command::new("llvm-nm").args(["--extern-only", "--defined-only"]).arg(case.path(archive)))
}

fn assert_symbol(symbols: &str, symbol: &str) {
    assert!(
        symbols.lines().any(|line| line.split_ascii_whitespace().last() == Some(symbol)),
        "missing defined COFF symbol {symbol}"
    );
}

#[test]
fn msvc_lto_preserve_symbols() {
    if !has("llvm-nm") || !has_rust_1_102() {
        eprintln!("skipping: requires llvm-nm and the upstream Rust 1.102 compiler");
        return;
    }
    let case = Case::new(MSVC32);
    case.source(
        "preserve.rs",
        &format!(
            r#"{NO_CORE}
#[lang = "sync"]
pub trait Sync {{}}
impl Sync for u32 {{}}
#[lang = "copy"]
pub trait Copy {{}}
impl Copy for u32 {{}}
#[no_mangle]
pub extern "C" fn __rust_lto_preserve_plain(x: u32) -> u32 {{ x }}
#[no_mangle]
pub extern "stdcall" fn rust_lto_preserve_stdcall(a: u32, _: u32) -> u32 {{ a }}
#[no_mangle]
pub static RUST_LTO_PRESERVE_DATA: u32 = 42;
"#
        ),
    );
    run(case.rustc("preserve.rs").env("RUSTC_BOOTSTRAP", "1").args([
        "--crate-type=staticlib",
        "-Clto=thin",
        "-Ccodegen-units=16",
        "-Cpanic=abort",
        "-O",
        "-o",
        "preserve.lib",
    ]));
    let symbols = defined(&case, "preserve.lib");
    for expected in ["___rust_lto_preserve_plain", "_rust_lto_preserve_stdcall@8", "_RUST_LTO_PRESERVE_DATA"] {
        assert_symbol(&symbols, expected);
    }
}

#[test]
fn staticlib_rename_internal_symbols_coff() {
    if !has("llvm-nm") || !has_rust_1_102() {
        eprintln!("skipping: requires llvm-nm and the upstream Rust 1.102 compiler");
        return;
    }
    for target in [MSVC32, MSVC, GNU32, "arm64ec-pc-windows-msvc"] {
        if !has_target(target) {
            eprintln!("skipping: requires {target}");
            continue;
        }
        let case = Case::new(target);
        case.source("decorated.rs", include_str!("fixtures/staticlib-rename-coff/decorated_lib.rs"));
        let build = |flags: &[&str]| {
            case.rustc("decorated.rs")
                .env("RUSTC_BOOTSTRAP", "1")
                .args(["--crate-type=staticlib", "-O", "-Zstaticlib-rename-internal-symbols", "-o", "renamed.lib"])
                .args(flags)
                .output()
                .unwrap()
        };
        for (flags, warn) in [(&[][..], false), (&["-Zstaticlib-hide-internal-symbols"][..], true)] {
            let output = build(flags);
            let stderr = String::from_utf8_lossy(&output.stderr);
            assert!(output.status.success(), "{stderr}");
            assert_eq!(
                stderr.contains("-Zstaticlib-hide-internal-symbols only supports ELF and Mach-O targets"),
                warn,
                "{stderr}"
            );
            let symbols = defined(&case, "renamed.lib");
            assert!(
                symbols
                    .lines()
                    .any(|line| line.split_ascii_whitespace().last().is_some_and(|name| name.contains(".rs"))),
                "no renamed internal symbols for {target}"
            );
            let prefix = match target {
                MSVC32 | GNU32 => "_",
                "arm64ec-pc-windows-msvc" => "#",
                _ => "",
            };
            for symbol in ["decorated_cdecl", "decorated_calls_internal"] {
                assert_symbol(&symbols, &format!("{prefix}{symbol}"));
            }
            if matches!(target, MSVC32 | GNU32) {
                assert_symbol(&symbols, "_decorated_stdcall@8");
                assert_symbol(&symbols, "@decorated_fastcall@8");
            }
            if matches!(target, MSVC32 | MSVC) {
                assert_symbol(&symbols, "decorated_vectorcall@@8");
            }
        }
        if matches!(target, MSVC | MSVC32) {
            check_base_and_dual_exports(&case);
        }
    }
}

fn check_base_and_dual_exports(case: &Case) {
    case.source("base.rs", include_str!("fixtures/staticlib-rename-coff/lib.rs"));
    case.source("main.c", include_str!("fixtures/staticlib-rename-coff/main.c"));
    case.source("liba.rs", include_str!("fixtures/staticlib-rename-coff/liba.rs"));
    case.source("libb.rs", include_str!("fixtures/staticlib-rename-coff/libb.rs"));
    case.source("dual_main.c", include_str!("fixtures/staticlib-rename-coff/dual_main.c"));
    let compile = |source: &str, output: &str| {
        let result = case
            .rustc(source)
            .env("RUSTC_BOOTSTRAP", "1")
            .args(["-O", "-Zstaticlib-rename-internal-symbols", "--print=native-static-libs", "-o", output])
            .output()
            .unwrap();
        let text = String::from_utf8(result.stderr).unwrap();
        assert!(result.status.success(), "{text}");
        text.lines().find_map(|line| line.strip_prefix("note: native-static-libs: ")).unwrap().to_owned()
    };
    let runtime = compile("base.rs", "base.lib");
    let prefix = if matches!(case.target, MSVC32 | GNU32) { "_" } else { "" };
    let symbols = defined(case, "base.lib");
    for exported in ["my_add", "my_hash_lookup", "call_internal", "my_safe_div"] {
        assert_symbol(&symbols, &format!("{prefix}{exported}"));
    }

    if !has("clang") || !super::support::msvc_std_target(case.target) {
        eprintln!("skipping: clang is not available");
        return;
    }
    compile("liba.rs", "producer_a.lib");
    compile("libb.rs", "producer_b.lib");
    case.source("crt.rs", &format!("#![no_main]\n{NO_CORE}"));
    for (source, exe, libs) in [
        ("main.c", "base.exe", &["base.lib"][..]),
        ("dual_main.c", "dual.exe", &["producer_a.lib", "producer_b.lib"][..]),
    ] {
        let obj = case.temp.cc_flags(
            case.target,
            source,
            &std::fs::read_to_string(case.path(source)).unwrap(),
            &["-fms-runtime-lib=dll", "-ffreestanding"],
        );
        let mut command = case.msvc_rustc("crt.rs");
        command
            .env("RUSTC_BOOTSTRAP", "1")
            .args(["-Cpanic=abort", "-Clink-arg=/subsystem:console", "-Clink-arg=/defaultlib:vcruntime", "-o", exe])
            .arg(format!("-Clink-arg={}", obj.display()))
            .args(libs.iter().map(|lib| format!("-Clink-arg={lib}")))
            .args(runtime.split_ascii_whitespace().map(|arg| format!("-Clink-arg={arg}")));
        run(&mut command);
        case.execute(exe, &[], 0);
    }
}
