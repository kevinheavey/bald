use bald_test_support_pe::pe::{has, readobj, run};

use super::support::{Case, NO_CORE};

#[test]
fn arm64ec_import_export_static() {
    // The pinned upstream harness selects AArch64 MSVC for both DLLs.
    if !has("llvm-readobj") {
        eprintln!("requires llvm-readobj");
        return;
    }
    let case = Case::new("aarch64-pc-windows-msvc");
    case.source(
        "export.rs",
        &format!(
            r#"{NO_CORE}
#[lang = "sync"]
pub trait Sync {{}}
impl Sync for i32 {{}}
#[lang = "copy"]
pub trait Copy {{}}
impl Copy for i32 {{}}
#[lang = "drop_glue"]
pub unsafe fn drop_glue<T: ?Sized>(_: &mut T) {{}}
pub static VALUE: i32 = 42;
"#
        ),
    );
    case.source(
        "import.rs",
        r#"
#![feature(no_core)]
#![no_core]
extern crate export;
#[no_mangle]
pub extern "C" fn get_value() -> i32 { export::VALUE }
"#,
    );
    for (source, crate_type) in [("export", "dylib"), ("import", "cdylib")] {
        run(case.msvc_rustc(&format!("{source}.rs")).env("RUSTC_BOOTSTRAP", "1").args([
            "--crate-type",
            crate_type,
            "-Cpanic=abort",
            "-Clink-arg=/noentry",
            "-Clink-arg=/nodefaultlib",
            "-o",
            &format!("{source}.dll"),
        ]));
    }
    let exports = readobj(&["--coff-exports", "--file-headers"], &case.path("export.dll"));
    assert!(exports.contains("IMAGE_FILE_MACHINE_ARM64"), "{exports}");
    let name = exports
        .lines()
        .filter_map(|line| line.trim().strip_prefix("Name: "))
        .find(|name| name.contains("VALUE"))
        .expect("Rust static exported");
    assert!(!name.starts_with('#'), "{name}");
    let imports = readobj(&["--coff-imports", "--file-headers"], &case.path("import.dll"));
    assert!(imports.contains("IMAGE_FILE_MACHINE_ARM64"), "{imports}");
    assert!(imports.contains("Name: export.dll"), "{imports}");
    assert!(
        imports.lines().any(|line| line
            .trim()
            .strip_prefix("Symbol: ")
            .and_then(|symbol| symbol.split_once(" ("))
            .is_some_and(|(symbol, _)| symbol == name)),
        "{imports}"
    );
}
