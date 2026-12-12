//! wasm-ld traces and memory sizes that Bald wrote differently from LLD 23,
//! found in a sixth CLI audit. These are regression tests for open bugs:
//! each fails until its bug is fixed.

use crate::harness::{BALD, LLD, W, memory_limits};
use bald_test_support_wasm_objects::Linker;

/// `-y` lines of a link of `args` by `linker`, sorted.
fn traces(w: &W, linker: Linker, args: &[&str]) -> Vec<String> {
    let out = w.run_ok(linker, args);
    let mut lines: Vec<String> = out.stdout.lines().chain(out.stderr.lines()).map(str::to_owned).collect();
    lines.retain(|line| line.contains(": definition of ") || line.contains(": reference to "));
    lines.sort();
    lines
}

/// wasm-ld's `-y` reports a definition in a shared library
/// (`libx.so: definition of ext_fn`) and the linker's own definitions
/// (`<internal>: definition of __heap_base`). Bald reported neither, only
/// the object's references.
#[test]
fn trace_symbol_reports_shared_library_and_linker_definitions() {
    let Some(w) = W::new() else { return };
    let pic = ["-fPIC", "-fvisibility=default"];
    let lib = w.obj("lib", "int ext_var = 10; int ext_fn(int x) { return x * 2; }\n", &pic);
    w.run_ok(LLD, &["-shared", lib.to_str().unwrap(), "-o", "libx.so"]);
    w.obj("main", "extern int ext_var; int ext_fn(int); void _start(void) { ext_fn(ext_var); }\n", &pic);
    let args = ["-pie", "libx.so", "main.o", "-y", "ext_fn", "-y", "ext_var", "-o", "out.wasm"];
    assert_eq!(traces(&w, BALD, &args), traces(&w, LLD, &args));
    w.obj(
        "ls",
        "extern char __heap_base[], __data_end[];\nvoid *arr[] = {__heap_base, __data_end};\nvoid _start(void) {}\n",
        &[],
    );
    let args = ["ls.o", "--export=arr", "-y", "__heap_base", "-y", "__data_end", "-o", "out.wasm"];
    assert_eq!(traces(&w, BALD, &args), traces(&w, LLD, &args));
}

/// A PIC module has no stack of its own, so wasm-ld sizes its memory with
/// `--page-size=1` to the data exactly (21 bytes). Bald still aligned a
/// stack bottom to 16 and asked for 32.
#[test]
fn pic_memory_with_byte_pages_is_not_rounded_for_a_stack() {
    let Some(w) = W::new() else { return };
    w.obj("o3", "char odd[21] = {1};\nchar *get(void) { return odd; }\n", &["-fPIC", "-fvisibility=default"]);
    for linker in [BALD, LLD] {
        w.run_ok(linker, &["-shared", "o3.o", "--page-size=1", "-o", "out.wasm"]);
        assert_eq!(memory_limits(&w.path("out.wasm"), true).1, 21, "{linker:?}");
    }
}

/// wasm-ld aligns the heap base to 16 when an input references
/// `__heap_base`, even if garbage collection drops that reference; with
/// `--page-size=1` the memory is then 65552 bytes. Bald aligned it only when
/// the reference survived GC, and asked for 65541.
#[test]
fn heap_base_alignment_follows_references_not_liveness() {
    let Some(w) = W::new() else { return };
    w.obj(
        "odd",
        "char odd[5] = {1, 2, 3, 4, 5};\nextern char __heap_base[];\n\
         void *hb(void) { return __heap_base; }\nvoid _start(void) { odd[1]++; }\n",
        &[],
    );
    let sizes = [BALD, LLD].map(|linker| {
        w.run_ok(linker, &["odd.o", "--page-size=1", "-o", "out.wasm"]);
        memory_limits(&w.path("out.wasm"), false).1
    });
    assert_eq!(sizes[0], sizes[1]);
}
