use std::fs;

use bald_test_support_pe::pe::{has, readobj, run};

use super::support::{Case, MSVC, NO_CORE, msvc_std, windows_cases};

#[test]
fn windows_safeseh() {
    let case = Case::new(MSVC);
    case.source(
        "dllexport.rs",
        &format!(
            r#"{NO_CORE}
#[no_mangle]
pub extern "C" fn exported() -> i32 {{ 42 }}
"#
        ),
    );
    let bootstrap = "1";
    run(case.msvc_rustc("dllexport.rs").env("RUSTC_BOOTSTRAP", bootstrap).args([
        "--crate-type=cdylib",
        "-Cpanic=abort",
        "-Clink-arg=/noentry",
        "-Clink-arg=/nodefaultlib",
        "-o",
        "dllexport.dll",
    ]));
    case.source(
        "archive.rs",
        &format!(
            r#"{NO_CORE}
#[no_mangle]
pub extern "C" fn archived() -> i32 {{ 42 }}
"#
        ),
    );
    run(case.rustc("archive.rs").env("RUSTC_BOOTSTRAP", bootstrap).args([
        "--crate-type=rlib",
        "-Cpanic=abort",
        "-o",
        "libarchive.rlib",
    ]));
    case.source(
        "consumer.rs",
        &format!(
            r#"#![no_main]
{NO_CORE}
extern "C" {{ fn archived() -> i32; }}
#[no_mangle]
pub extern "C" fn entry() -> i32 {{ unsafe {{ archived() }} }}
"#
        ),
    );
    run(case.msvc_rustc("consumer.rs").env("RUSTC_BOOTSTRAP", bootstrap).args([
        "-Cpanic=abort",
        "-Clink-arg=/entry:entry",
        "-Clink-arg=/subsystem:console",
        "-Clink-arg=/nodefaultlib",
        "-Clink-arg=/wholearchive:libarchive.rlib",
        "-o",
        "consumer.exe",
    ]));
    case.execute("consumer.exe", &[], 42);
}

#[test]
fn msvc_lld_thinlto_imp_symbols() {
    if !msvc_std() {
        return;
    }
    let case = Case::new(MSVC);
    case.source(
        "issue_81408.rs",
        r#"
use std::sync::atomic::{AtomicPtr, Ordering};
#[inline(always)]
pub fn memrchr() {
    fn detect() {}
    static CROSS_CRATE_STATIC_ITEM: AtomicPtr<()> = AtomicPtr::new(detect as *mut ());
    let address = CROSS_CRATE_STATIC_ITEM.load(Ordering::SeqCst);
    unsafe { std::mem::transmute::<*mut (), fn()>(address)() }
}
"#,
    );
    run(case.rustc("issue_81408.rs").args(["--crate-type=rlib", "-O"]));
    case.source("main.rs", "extern crate issue_81408; fn main() { issue_81408::memrchr(); }");
    run(case.msvc_rustc("main.rs").args(["-Clto=thin", "-O", "-o", "bald.exe"]));
    case.execute("bald.exe", &[], 0);
    if cfg!(windows) {
        run(case.rustc("main.rs").args(["-Clinker=link.exe", "-Clto=thin", "-O", "-o", "msvc.exe"]));
        case.execute("msvc.exe", &[], 0);
    }
}

#[test]
fn msvc_wholearchive() {
    if !msvc_std() || !has("llvm-readobj") {
        eprintln!("skipping: requires the MSVC SDK and llvm-readobj");
        return;
    }
    let case = Case::new(MSVC);
    case.source(
        "staticlib.rs",
        r#"
#[no_mangle]
pub extern "C" fn hello() { println!("Hello world!"); }
#[no_mangle]
pub extern "C" fn number() -> u32 { 42 }
"#,
    );
    let output = case
        .rustc("staticlib.rs")
        .args(["--crate-type=staticlib", "--print=native-static-libs", "-o", "native.lib"])
        .output()
        .unwrap();
    let diagnostics = String::from_utf8(output.stderr).unwrap();
    assert!(output.status.success(), "{diagnostics}");
    let native = diagnostics.lines().find_map(|line| line.strip_prefix("note: native-static-libs: ")).unwrap();
    case.source("exports.def", "LIBRARY producer\nEXPORTS\nhello\nnumber\n");
    case.source("link.rs", NO_CORE);
    for (name, input) in [("ordinary", "native.lib"), ("whole", "/wholearchive:native.lib")] {
        let dll = format!("{name}.dll");
        run(case
            .msvc_rustc("link.rs")
            .env("RUSTC_BOOTSTRAP", "1")
            .args(["--crate-type=cdylib", "-Cpanic=abort", "-Clink-arg=/def:exports.def", "-o", &dll])
            .arg(format!("-Clink-arg={input}"))
            .arg("-Clink-arg=/defaultlib:vcruntime")
            .args(native.split_ascii_whitespace().map(|arg| format!("-Clink-arg={arg}"))));
        let exports = readobj(&["--coff-exports"], &case.path(&dll));
        assert!(exports.lines().any(|line| line.trim() == "Name: hello"), "{exports}");
        assert!(exports.lines().any(|line| line.trim() == "Name: number"), "{exports}");
    }
}

#[test]
fn native_link_modifier_whole_archive() {
    if !has("clang") || !has("llvm-ar") {
        eprintln!("skipping: requires clang and llvm-ar");
        return;
    }
    for case in windows_cases() {
        let source = r#"
extern "C" int puts(const char *);
extern "C" int fflush(void *);
struct Init { Init() { puts("static-initializer."); fflush(nullptr); } };
static Init init;
"#;
        let flags: &[_] = if case.target == MSVC { &["-fms-runtime-lib=dll"] } else { &[] };
        let object = case.temp.cc_flags(case.target, "constructor.cpp", source, flags);
        case.temp.llvm_ar("libconstructor.a", &[&object]);
        case.source("direct.rs", r#"fn main() { println!("directly_linked."); }"#);
        run(case.link_rustc("direct.rs").args(["-lstatic:+whole-archive=constructor", "-o", "direct.exe"]));
        expect_init(&case, "direct.exe", &[], true, "directly_linked.");

        case.source("test.rs", r#"#[test] fn fixture() { println!("ran the test"); }"#);
        for (modifier, exe, should_initialize) in [
            ("-lstatic:+whole-archive=constructor", "forced.exe", true),
            ("-lstatic:-whole-archive=constructor", "lazy.exe", false),
        ] {
            run(case.link_rustc("test.rs").args(["--test", modifier, "-o", exe]));
            expect_init(&case, exe, &["--nocapture"], should_initialize, "ran the test");
        }

        case.source("cmdline.rs", r#"pub fn hello() { println!("indirectly_linked."); }"#);
        run(case.rustc("cmdline.rs").args(["--crate-type=rlib", "-lstatic:-bundle,+whole-archive=constructor"]));
        case.source("indirect.rs", "extern crate cmdline; fn main() { cmdline::hello(); }");
        run(case.link_rustc("indirect.rs").args(["-o", "indirect.exe"]));
        expect_init(&case, "indirect.exe", &[], true, "indirectly_linked.");

        case.source(
            "attribute.rs",
            r#"
#[link(name = "constructor", kind = "static", modifiers = "-bundle,+whole-archive")]
extern "C" {}
pub fn hello() { println!("native_lib_in_src."); }
"#,
        );
        run(case.rustc("attribute.rs").arg("--crate-type=rlib"));
        case.source("via_attr.rs", "extern crate attribute; fn main() { attribute::hello(); }");
        run(case.link_rustc("via_attr.rs").args(["-o", "via_attr.exe"]));
        expect_init(&case, "via_attr.exe", &[], true, "native_lib_in_src.");
    }
}

fn expect_init(case: &Case, exe: &str, args: &[&str], initialized: bool, output: &str) {
    let image = fs::read(case.path(exe)).unwrap();
    let marker = b"static-initializer.";
    assert_eq!(image.windows(marker.len()).any(|bytes| bytes == marker), initialized, "{exe}");
    if let Some(stdout) = case.execute(exe, args, 0) {
        assert_eq!(stdout.contains("static-initializer."), initialized, "{stdout}");
        assert!(stdout.contains(output), "{stdout}");
        if initialized {
            assert!(stdout.starts_with("static-initializer."), "{stdout}");
        }
    }
}
