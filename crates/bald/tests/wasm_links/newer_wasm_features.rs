use std::ffi::OsStr;

use crate::harness::clang_at_least;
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

/// Clang 23's `-mrelaxed-atomics` writes memory orderings into the code. Bald
/// reads instructions only in objects that may use segments by index, and the
/// constant 1148 looks like `memory.init`, so it refused this object.
#[test]
fn atomic_orderings_link_beside_a_constant_that_looks_like_memory_init() {
    let Some(dir) = wasm_setup() else { return };
    let Some(clang) = clang_at_least(23) else { return };
    let source = dir.path().join("ra.c");
    let text = "struct s { int pad[63]; _Atomic int v; };\n\
         int data = 3;\n\
         int *where(void) { return &data; }\n\
         int get(struct s *p) { return __c11_atomic_load(&p->v, __ATOMIC_ACQUIRE) + 1148; }\n\
         void fence(void) { __c11_atomic_thread_fence(__ATOMIC_ACQ_REL); }\n";
    std::fs::write(&source, text).unwrap();
    let object = dir.path().join("ra.o");
    let status = std::process::Command::new(clang)
        .args(["--target=wasm32", "-O2", "-matomics", "-mbulk-memory", "-mrelaxed-atomics", "-c"])
        .arg(&source)
        .arg("-o")
        .arg(&object)
        .status();
    assert!(status.unwrap().success());
    let args = [object.as_os_str(), OsStr::new("--no-entry"), OsStr::new("--export-all"), OsStr::new("--strip-all")];
    let reference = wasm_link(true, &args, &dir.path().join("lld.wasm"));
    assert!(reference.windows(3).any(|bytes| bytes == [0xfe, 0x10, 0x22]), "clang wrote no ordering");
    assert_eq!(wasm_link(false, &args, &dir.path().join("bald.wasm")), reference);
}
