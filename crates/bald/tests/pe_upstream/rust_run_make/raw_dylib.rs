use std::fs;

use bald_test_support_pe::pe::{has, mingw_tool, readobj, run};

use super::support::{Case, GNU, gnu_tools, windows_cases};

#[test]
fn raw_dylib_whitespace() {
    if !gnu_tools() || !has("llvm-readobj") {
        eprintln!("skipping: requires llvm-readobj");
        return;
    }
    let dlltool = mingw_tool("x86_64", "dlltool");
    if !has(&dlltool) {
        eprintln!("skipping: requires {dlltool}");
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
        eprintln!("skipping: requires llvm-readobj");
        return;
    }
    for case in windows_cases() {
        if case.target == GNU && !has(&mingw_tool("x86_64", "dlltool")) {
            eprintln!("skipping: requires a MinGW dlltool for the GNU lane");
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

#[test]
fn raw_dylib_cross_compilation() {
    use super::support::{GNU32, NO_CORE};

    if !has("llvm-objdump") || !has("llvm-readobj") {
        eprintln!("skipping: requires llvm-objdump and llvm-readobj");
        return;
    }
    for (target, expected, other) in [(GNU32, "coff-i386", "coff-x86-64"), (GNU, "coff-x86-64", "coff-i386")] {
        let case = Case::new(target);
        let arch = target.split('-').next().unwrap();
        if !has(&mingw_tool(arch, "dlltool")) {
            eprintln!("skipping: requires a MinGW dlltool for {target}");
            continue;
        }
        case.source(
            "upstream.rs",
            &format!(
                r#"{NO_CORE}
#[link(name = "provider", kind = "raw-dylib")]
extern "C" {{ fn imported(); }}
pub fn call() {{ unsafe {{ imported(); }} }}
"#
            ),
        );
        run(case.rustc("upstream.rs").env("RUSTC_BOOTSTRAP", "1").args(["--crate-type=rlib", "-Cpanic=abort"]));
        let members = run(std::process::Command::new("llvm-objdump").arg("-a").arg(case.path("libupstream.rlib")));
        assert!(members.contains(&format!("file format {expected}")), "{members}");
        assert!(!members.contains(&format!("file format {other}")), "{members}");
    }
}

#[test]
fn raw_dylib_custom_dlltool() {
    if !gnu_tools() || !has("llvm-readobj") {
        eprintln!("skipping: needs the COFF tools and llvm-readobj");
        return;
    }
    let dlltool = mingw_tool("x86_64", "dlltool");
    if !has(&dlltool) {
        eprintln!("skipping: requires {dlltool}");
        return;
    }
    let case = Case::new(GNU);
    #[cfg(windows)]
    let (wrapper, contents) =
        ("wrapper.cmd", "@echo called custom dlltool>\"%BALD_DLLTOOL_MARKER%\"\r\n@\"%BALD_DLLTOOL_FOR_TEST%\" %*\r\n");
    #[cfg(unix)]
    let (wrapper, contents) = (
        "wrapper",
        "#!/bin/sh\nprintf 'called custom dlltool\\n' >\"$BALD_DLLTOOL_MARKER\"\nexec \"$BALD_DLLTOOL_FOR_TEST\" \"$@\"\n",
    );
    case.source(wrapper, contents);
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        fs::set_permissions(case.path(wrapper), fs::Permissions::from_mode(0o700)).unwrap();
    }
    case.source(
        "consumer.rs",
        r#"
#[link(name = "provider", kind = "raw-dylib")]
extern "C" { fn imported(); }
fn main() { unsafe { imported(); } }
"#,
    );
    run(case
        .gnu_rustc("consumer.rs")
        .env("BALD_DLLTOOL_FOR_TEST", dlltool)
        .env("BALD_DLLTOOL_MARKER", case.path("marker.txt"))
        .arg(format!("-Cdlltool={}", case.path(wrapper).display()))
        .args(["-o", "consumer.exe"]));
    let marker = fs::read_to_string(case.path("marker.txt")).unwrap();
    assert_eq!(marker.trim(), "called custom dlltool");
    let imports = readobj(&["--coff-imports"], &case.path("consumer.exe"));
    assert!(imports.contains("Name: provider.dll") && imports.contains("Symbol: imported "), "{imports}");
}
