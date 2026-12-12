//! A lazy archive member must match the memory width even when unreferenced.

use crate::harness::{BALD, LLD, W};

/// wasm-ld refuses an archive holding an object of the other memory width
/// ("must specify -mwasm64 to process wasm64 object files"), whether or not
/// the member is extracted. Bald checked only the objects it loaded, so the
/// link succeeded.
#[test]
fn archive_member_of_the_other_memory_width_is_refused() {
    let Some(w) = W::new() else { return };
    let main = w.obj("main", "extern int foo(void);\nint _start(void) { return foo(); }\n", &[]);
    let foo = w.obj("foo", "int foo(void) { return 1; }\n", &[]);
    let wide = w.obj("wide", "int g(void) { return 2; }\n", &["--target=wasm64-unknown-unknown"]);
    for (name, members) in [("first.a", [&wide, &foo]), ("last.a", [&foo, &wide])] {
        let archive = w.archive(name, &members);
        for linker in [LLD, BALD] {
            let out = w.fail(linker, &[main.as_os_str(), archive.as_os_str(), "-o".as_ref(), "out.wasm".as_ref()]);
            assert!(out.failed() && out.stderr.contains("wide.o"), "{linker:?}: {}", out.stderr);
        }
    }
}
