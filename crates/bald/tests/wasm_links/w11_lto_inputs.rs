//! LTO links Bald refused where wasm-ld links: bitcode for another target
//! in an archive nothing extracts from, and shared memory compiling bitcode
//! that names no features.

use crate::harness::W;
use serde_json::json;

/// An archive member that is bitcode for another target is passed over
/// unless extracted, as in wasm-ld, and loads no libLTO for it.
#[test]
fn foreign_bitcode_archive_members_are_passed_over() {
    let Some(t) = W::new() else { return };
    let main = t.obj("foreign_main", "int f(int x) { return x + 2; }", &[]);
    let foreign = t.compile("foreign_x86.c", "int g(int x) { return x; }", &["--target=x86_64-linux", "-O2", "-flto"]);
    let wasm = t.obj("foreign_wasm", "int g(int x) { return x * 3; }", &[]);
    let library = t.archive("libforeign.a", &[&foreign, &wasm]);
    t.compare(&[&main, &library], &["--export=f"], "e.f(5)", json!(7));
}

/// Like wasm-ld, a shared memory compiles LTO code with atomics and bulk
/// memory even when the bitcode's CPU has neither.
#[test]
fn shared_memory_lto_compiles_with_atomics() {
    let Some(t) = W::new() else { return };
    let object = t.compile(
        "shared_lto.c",
        "_Thread_local int t;\nint f(int x) { t += x; return t; }",
        &["--target=wasm32", "-O2", "-flto", "-mcpu=mvp"],
    );
    let flags = ["--export=f", "--shared-memory", "--max-memory=131072"];
    t.compare(&[&object], &flags, "[e.f(3),e.f(4)]", json!([3, 7]));
}
