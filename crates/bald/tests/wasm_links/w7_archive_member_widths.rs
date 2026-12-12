//! wasm-ld input checks that Bald skipped, found in a seventh CLI audit.
//! These are regression tests for open bugs: each fails until its bug is
//! fixed.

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
    let archive = w.archive("mix.a", &[&foo, &wide]);
    for linker in [LLD, BALD] {
        let out = w.run(linker, &[main.as_os_str(), archive.as_os_str(), "-o".as_ref(), "out.wasm".as_ref()]);
        assert!(!out.ok(), "{linker:?} linked a wasm32 module with a wasm64 member: {}", out.stderr);
    }
}
