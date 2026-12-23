use std::process::Command;

use bald_test_support_pe::pe::{has, readobj, run};

use super::support::{Case, GCC, GNU, gnu_tools};

#[test]
fn compiler_rt_works_on_mingw() {
    let cxx = "x86_64-w64-mingw32-g++";
    if !gnu_tools() || !has(cxx) || !has("llvm-ar") || !has("llvm-readobj") {
        eprintln!("skipping: requires MinGW g++, llvm-ar and llvm-readobj");
        return;
    }
    let case = Case::new(GNU);
    case.source(
        "native.cpp",
        r#"
extern "C" int native_value(int value) {
    int *p = new int(value);
    int result = *p;
    delete p;
    return result;
}
"#,
    );
    run(Command::new(cxx).current_dir(case.temp.dir.path()).args(["-c", "native.cpp", "-o", "native.obj"]));
    case.temp.llvm_ar("libnative.a", &[&case.path("native.obj")]);
    case.source(
        "runtime.rs",
        r#"
extern "C" { fn native_value(value: i32) -> i32; }
fn main() {
    let exponent = unsafe { native_value(3) };
    assert_eq!(std::hint::black_box(7f32).powi(exponent), 343f32);
}
"#,
    );
    run(case.gnu_rustc("runtime.rs").args([
        "-lstatic=native",
        "-lstatic=stdc++",
        "-Ctarget-feature=+crt-static",
        "-o",
        "runtime.exe",
    ]));
    let headers = readobj(&["--file-headers"], &case.path("runtime.exe"));
    assert!(headers.contains("IMAGE_FILE_MACHINE_AMD64"), "{headers}");
    case.execute("runtime.exe", &[], 0);
}

#[test]
fn mingw_export_call_convention() {
    if !gnu_tools() || !has("llvm-readobj") {
        eprintln!("skipping: requires llvm-readobj");
        return;
    }
    let case = Case::new(GNU);
    case.source(
        "foo.rs",
        r#"
#[no_mangle]
pub extern "system" fn bar() -> i32 { 42 }
"#,
    );
    run(case.gnu_rustc("foo.rs").args([
        "--crate-type=cdylib",
        "-Clink-arg=-Wl,--out-implib,libfoo.dll.a",
        "-o",
        "foo.dll",
    ]));
    let exports = readobj(&["--coff-exports"], &case.path("foo.dll"));
    assert!(exports.lines().any(|line| line.trim() == "Name: bar"), "{exports}");
    case.source(
        "consumer.c",
        r#"
__declspec(dllimport) int bar(void);
int main(void) { return bar() == 42 ? 0 : 1; }
"#,
    );
    run(case.gnu_driver(GCC).args(["consumer.c", "libfoo.dll.a", "-o", "consumer.exe"]));
    let imports = readobj(&["--coff-imports"], &case.path("consumer.exe"));
    assert!(imports.contains("Name: foo.dll") && imports.contains("Symbol: bar "), "{imports}");
    case.execute("consumer.exe", &[], 0);
}
