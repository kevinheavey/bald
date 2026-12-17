use bald_test_support_drivers::CheckedCommand;
use bald_test_support_lto::{helper::native_helper, llvm_toolchain};
use std::process::Command;

/// A C++ inline variable whose prevailing copy is a native object's weak
/// definition: the ThinLTO copy must not be folded to its initializer, as
/// the native code writes it.
#[test]
fn thin_reads_an_odr_variable_that_native_code_writes() {
    let bald = bald_test_support_base::bald_executable();
    let helper_dir = bald.parent().unwrap().join("lto-capi-test-helpers");
    std::fs::create_dir_all(&helper_dir).unwrap();
    let Some(helper) = native_helper(&helper_dir.join(bald.file_name().unwrap())) else {
        return;
    };
    let (bin, library) = llvm_toolchain();
    let t = tempfile::tempdir().unwrap();
    let path = |name: &str| t.path().join(name);
    let compile = |name: &str, source: &str, flags: &[&str]| {
        std::fs::write(path(name), format!("inline long setting = 22;\n{source}")).unwrap();
        Command::new(bin.join("clang++"))
            .args(["--target=x86_64-apple-macos11", "-std=c++17", "-O2", "-c"])
            .args(flags)
            .arg(path(name))
            .arg("-o")
            .arg(path(&format!("{name}.o")))
            .checked_output();
    };
    compile("native.cpp", "void bump(long x) { setting += x; }\n", &[]);
    compile("main.cpp", "void bump(long);\nint main() { bump(100); return int(setting); }\n", &["-flto=thin"]);
    let sdk = path("sdk/usr/lib");
    std::fs::create_dir_all(&sdk).unwrap();
    std::fs::write(sdk.join("libSystem.tbd"), "--- !tapi-tbd\ntbd-version: 4\ntargets: [ x86_64-macos ]\ninstall-name: '/usr/lib/libSystem.B.dylib'\nexports:\n  - targets: [ x86_64-macos ]\n    symbols: [ dyld_stub_binder ]\n...\n").unwrap();
    let output = path("out");
    Command::new(&bald)
        .env("BALD_CACHE", "0")
        .args(["--no-fork", "-arch", "x86_64", "-platform_version", "macos", "11.0", "13.0", "-syslibroot"])
        .arg(path("sdk"))
        .args(["-lSystem", "-lto_library"])
        .arg(&library)
        .arg("--lto-adapter")
        .arg(&helper)
        .args([path("native.cpp.o"), path("main.cpp.o")])
        .arg("-o")
        .arg(&output)
        .checked_output();
    let code = Command::new(bin.join("llvm-objdump"))
        .args(["-d", "--no-show-raw-insn", "--disassemble-symbols=_main"])
        .arg(&output)
        .checked_output()
        .stdout;
    let code = String::from_utf8(code).unwrap();
    // main must load the variable after bump returns, not return 22.
    assert!(!code.contains("$0x16"), "{code}");
    assert!(code.lines().skip_while(|line| !line.contains("call")).any(|line| line.contains("(%")), "{code}");
}
