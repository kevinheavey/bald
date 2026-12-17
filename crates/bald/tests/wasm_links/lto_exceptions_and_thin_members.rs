//! LTO code generation options libLTO 22 no longer derives, and the
//! release libLTO must be for bitcode in thin archives, compared with wasm-ld.

use crate::harness::{BALD, LLD, W, clang_at_least, execute_with, listing, lto_helper, p};
use bald_test_support_host_tools::skip_unless;

/// `-mllvm -wasm-enable-eh` asks for Wasm exception handling: LLVM 22's
/// backend takes the exception model only from TargetOptions, which wasm-ld
/// sets for it, so the module catches with the `__cpp_exception` tag.
#[test]
fn wasm_exception_options_reach_lto_code_generation() {
    skip_unless!(lto_helper());
    let Some(t) = W::new() else { return };
    let Some(clang) = clang_at_least(22) else { return };
    let source = "struct E { int v; };\nint thrower(int x);\n\
                  extern \"C\" int run(int x){ try { return thrower(x); } catch (E &e) { return e.v + 1000; } }";
    let flags = ["--target=wasm32", "-O2", "-fwasm-exceptions", "-flto"];
    let object = t.compile_with(&clang.replace("clang", "clang++"), "eh_run.cc", source, &flags);
    for linker in [BALD, LLD] {
        let link = ["--allow-undefined", "--export=run", "-mllvm", "-wasm-enable-eh"];
        let out = t.link(&[&object], &link, linker);
        assert!(listing(&out).0.contains(&"env.__cpp_exception:tag".to_owned()), "{linker:?}: {:?}", listing(&out));
    }
}

/// A thin archive's members are files of their own: the newest release
/// among their bitcode chooses libLTO as an ordinary archive's does.
#[test]
fn thin_archive_bitcode_chooses_the_lto_release() {
    skip_unless!(lto_helper());
    let Some(t) = W::new() else { return };
    let Some(newer) = clang_at_least(crate::harness::clang_major() + 1) else { return };
    let older = t.obj("thin_old", "int member(int);\nint run(int x){ return member(x) + 1; }", &["-flto=thin"]);
    let member = t.obj_with(&newer, "thin_new", "int member(int x){ return x * 2; }", &["-flto"]);
    t.llvm_ar(&["rcS", "--thin", "thin_new.a", p(&member)]);
    for linker in [BALD, LLD] {
        let out = t.link(&[p(&older), "thin_new.a"], &["--export=run"], linker);
        assert_eq!(execute_with(&out, "e.run(20)", "{}"), 41, "{linker:?}");
    }
}
