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

/// Bitcode whose symbol table another LLVM wrote (the variable makes it
/// say so), as an older library's is.
fn foreign_bitcode(t: &W, name: &str, source: &str) -> std::path::PathBuf {
    let input = t.path(&format!("{name}.c"));
    std::fs::write(&input, source).unwrap();
    let object = input.with_extension("o");
    let status = std::process::Command::new("clang")
        .env("LLVM_OVERRIDE_PRODUCER", "another-llvm")
        .args(["--target=wasm32-unknown-unknown", "-O1", "-flto", "-c"])
        .arg(&input)
        .arg("-o")
        .arg(&object)
        .status()
        .unwrap();
    assert!(status.success());
    object
}

/// Bitcode of another LLVM requests archive members in the order it names
/// their symbols, as its native object does.
#[test]
fn bitcode_of_another_llvm_extracts_members_in_source_order() {
    let Some(t) = W::new() else { return };
    let main = "int xx(void); int yy(void); int ra(void) { return xx() * 10 + yy(); }";
    let main = foreign_bitcode(&t, "order_main", main);
    let first = t.obj("order_yy", "int yy(void) { return 1; }", &[]);
    for (name, linkage) in [("weak", "__attribute__((weak))"), ("strong", "")] {
        let source = format!("int xx(void) {{ return 2; }} {linkage} int yy(void) {{ return 3; }}");
        let both = t.obj(&format!("order_{name}"), &source, &[]);
        let library = t.archive(&format!("order_{name}.a"), &[&first, &both]);
        t.compare(&[&library, &main], &["--export=ra"], "e.ra()", json!(23));
    }
}

/// Such bitcode keeps the weakness of what its file-scope assembly names.
#[test]
fn bitcode_of_another_llvm_keeps_weak_assembly_symbols() {
    let Some(t) = W::new() else { return };
    let weak = "extern int dd; int ra(void) { return dd; }\n\
        __asm__(\".weak dd\\n.type dd,@object\\n.section .data.dd,\\\"\\\",@\\ndd:\\n.int32 5\\n.size dd,4\\n.text\\n\");";
    let weak = foreign_bitcode(&t, "asm_weak", weak);
    // A native one: LLVM 23 cannot compile a module that defines a name in
    // both its assembly and its IR, for wasm-ld either.
    let strong = t.obj("asm_strong", "int dd = 9;", &[]);
    t.compare(&[&weak, &strong], &["--export=ra"], "e.ra()", json!(9));
    let missing = "extern int ee, pp; int ra(void) { return pp; }\n\
        __asm__(\".weak ee\\n.section .data.pp,\\\"\\\",@\\n.globl pp\\n.type pp,@object\\npp:\\n.int32 ee\\n.size pp,4\\n.text\\n\");";
    let missing = foreign_bitcode(&t, "asm_missing", missing);
    t.compare(&[&missing], &["--export=ra"], "e.ra()", json!(0));
}

/// A stub symbol LTO leaves no use of needs none of its dependencies; one
/// it keeps still does.
#[test]
fn stub_dependencies_follow_the_symbols_lto_leaves() {
    let Some(t) = W::new() else { return };
    let source = "int hook(int); int never(void) { return hook(3); } int ra(void) { return 5; }";
    let object = t.obj("stub_dead", source, &["-flto"]);
    let stub = t.path("stub_dead.so");
    std::fs::write(&stub, "#STUB\nhook: absent\n").unwrap();
    t.compare(&[&object, &stub], &["--export=ra"], "e.ra()", json!(5));
    let inputs = [object.to_str().unwrap(), stub.to_str().unwrap()];
    for linker in bald_test_support_wasm_objects::LINKERS {
        let result = t.fail(linker, &[&["--no-entry", "--export=never"], &inputs[..], &["-o", "x.wasm"]].concat());
        assert!(result.stderr.contains("undefined symbol: absent"), "{linker:?}: {}", result.stderr);
    }
}
