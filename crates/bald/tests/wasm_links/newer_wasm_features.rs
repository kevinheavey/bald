use std::ffi::OsStr;

use crate::support::{compile, setup_with, wasm_link};

/// A scratch directory, when clang, llvm-mc and the reference wasm-ld exist.
fn wasm_setup() -> Option<tempfile::TempDir> {
    setup_with(&["clang", "llvm-mc"])
}

/// The exports of a module as `(name, kind)`, in export-section order.
fn exports(module: &[u8]) -> Vec<(String, u8)> {
    bald_test_support_wasm_reader::exports(module).collect()
}

/// Wasm-ld exports only symbols of its global symbol table
/// (`Writer::calculateExports` walks `symtab->symbols()`), so an `export_name`
/// on a local (static) function is ignored: LLD 23.1.1 links the repro below
/// to a module exporting only `memory` and `gx` (LLD #44867). Bald honours the
/// object's export: `sx` is exported too, after LLD's exports.
#[test]
fn local_export_name_is_exported() {
    let Some(dir) = wasm_setup() else { return };
    let object = compile(
        dir.path(),
        "en",
        "__attribute__((export_name(\"sx\"), used)) static int s(void) { return 1; }\n\
         __attribute__((export_name(\"gx\"))) int g(void) { return 2; }\n",
        &["-O2"],
    );
    let args = [object.as_os_str(), OsStr::new("--no-entry")];
    let reference = exports(&wasm_link(true, &args, &dir.path().join("lld.wasm")));
    let mut ours = exports(&wasm_link(false, &args, &dir.path().join("bald.wasm")));
    assert_eq!(reference, [("memory".to_owned(), 2), ("gx".to_owned(), 0)]);
    ours.sort();
    assert_eq!(ours, [("gx".to_owned(), 0), ("memory".to_owned(), 2), ("sx".to_owned(), 0)]);
}
