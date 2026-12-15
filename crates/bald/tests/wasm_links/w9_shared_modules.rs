//! Shared modules whose definitions the loader may preempt, and those it
//! may not: table slots, partial links of PIC bitcode and relative
//! pointers.

use crate::harness::{BALD, LLD, W, p};
use bald_test_support_wasm_objects::LINKERS;
use serde_json::json;

/// A hidden alias of a weak function names the library's own body: its
/// table slot never calls the loader's winner, which the weak name imports.
#[test]
fn hidden_aliases_of_weak_functions_keep_their_table_slots() {
    let Some(t) = W::new() else { return };
    let library = t.obj(
        "weak_alias",
        "__attribute__((weak)) int wf(int x) { return x + 100; }\n\
         __attribute__((visibility(\"hidden\"))) int wf_alias(int) __attribute__((alias(\"wf\")));\n\
         int (*alias_ptr)(int) = wf_alias;\nint test(void) { return alias_ptr(1); }",
        &["-fPIC", "-fvisibility=default"],
    );
    for symbolic in [&[][..], &["-Bsymbolic"]] {
        for linker in LINKERS {
            let flags = [&["--shared", "--export=__wasm_call_ctors", "--export=test"], symbolic].concat();
            let out = t.link(&[&library], &flags, linker);
            assert_eq!(t.shared_execute(&out, "a.test()", "{}", false, 0), json!(101), "{symbolic:?} {linker:?}");
        }
    }
}

/// A partial link of PIC bitcode leaves its definitions preemptible: the
/// shared module it later becomes reaches them through the GOT.
#[test]
fn partial_links_of_pic_bitcode_keep_definitions_preemptible() {
    let Some(t) = W::new() else { return };
    let library = t.obj(
        "preemptible_lto",
        "__attribute__((weak)) int wd = 2;\nint libget(void) { return wd; }",
        &["-fPIC", "-fvisibility=default", "-flto", "-O1"],
    );
    let partial = t.path("preemptible_partial.o");
    t.run_ok(BALD, &["-r", "--no-incremental", p(&library), "-o", p(&partial)]);
    for linker in LINKERS {
        for input in [&library, &partial] {
            let out = t.link(&[input], &["--shared", "--export=__wasm_call_ctors", "--export=libget"], linker);
            // The loader's `wd` is the 10 it stored at 1024.
            let value = t.shared_execute(&out, "a.libget()", "{wd:1024}", false, 0);
            assert_eq!(value, json!(10), "{linker:?} {input:?}");
        }
    }
}

/// A relative pointer has no runtime relocation, so it cannot reach a
/// definition the loader may preempt (wasm-ld: an invalid runtime
/// relocation); a hidden one it can.
#[test]
fn relative_pointers_to_preemptible_data_are_refused() {
    let Some(t) = W::new() else { return };
    let source = |visibility: &str| {
        format!(
            "target triple = \"wasm32-unknown-unknown\"\n@glob = {visibility} global i32 77\n\
             @r = global {{ i32, i32 }} {{ i32 1, i32 sub (i32 ptrtoint (ptr @glob to i32), \
             i32 ptrtoint (ptr getelementptr (i8, ptr @r, i32 4) to i32)) }}\n\
             define i32 @via_rel() {{\n  %p = getelementptr i8, ptr @r, i32 4\n  %v = load i32, ptr %p\n\
               %t = getelementptr i8, ptr %p, i32 %v\n  %x = load i32, ptr %t\n  ret i32 %x\n}}\n"
        )
    };
    let flags = ["--shared", "--export=__wasm_call_ctors", "--export=via_rel"];
    let preemptible = t.compile("relative_default.ll", &source(""), &["--target=wasm32", "-fPIC", "-O1"]);
    for linker in [BALD, LLD] {
        let out = t.try_link(linker, &[&preemptible], &flags, &t.path("relative.wasm"));
        assert!(!out.ok(), "{linker:?} linked");
    }
    let hidden = t.compile("relative_hidden.ll", &source("hidden"), &["--target=wasm32", "-fPIC", "-O1"]);
    let out = t.link(&[&hidden], &flags, BALD);
    assert_eq!(t.shared_execute(&out, "a.via_rel()", "{}", false, 0), json!(77));
}
