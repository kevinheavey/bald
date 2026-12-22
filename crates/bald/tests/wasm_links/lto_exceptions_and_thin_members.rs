//! LTO code generation options libLTO 22 no longer derives, and the
//! release libLTO must be for bitcode in thin archives, and symbols that
//! bitcode's file-scope assembly defines, compared with wasm-ld.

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

/// An explicit `-mllvm -relocation-model` decides LTO's code model, as in
/// wasm-ld: a partial link made PIC with it can go into a shared library.
#[test]
fn an_explicit_relocation_model_reaches_lto_code_generation() {
    skip_unless!(lto_helper());
    let Some(t) = W::new() else { return };
    let source = "int d = 7;\n__attribute__((visibility(\"hidden\"))) int hd = 3;\nextern int extd;\n\
                  int g(void){ return d * 100 + hd * 10 + extd; }";
    let object = t.obj("reloc_model", source, &["-flto", "-fvisibility=default"]);
    for linker in [BALD, LLD] {
        let partial = t.path(&format!("reloc_model_{linker:?}.o"));
        t.run_ok(linker, &["-r", "-mllvm", "-relocation-model=pic", p(&object), "-o", p(&partial)]);
        let out = t.path(&format!("reloc_model_{linker:?}.so"));
        let shared = ["-shared", "--experimental-pic", "--allow-undefined", p(&partial), "-o", p(&out)];
        t.run_ok(LLD, &shared);
    }
}

/// LLVM's symbol table marks every symbol that file-scope assembly defines
/// as executable, data too: references to one as data are no kind mismatch.
#[test]
fn file_scope_assembly_data_in_bitcode() {
    skip_unless!(lto_helper());
    let Some(t) = W::new() else { return };
    let source = r#"
        __asm__(".section .data.ad,\"\",@\n.globl ad\nad:\n.int32 70\n.size ad,4\n");
        extern int ad;
        int own(void){ return ad; }"#;
    let user = "int own(void); extern int ad;\nint run(int x){ return x + ad + own(); }";
    for lto in [["-flto"], ["-flto=thin"]] {
        let assembled = t.obj("assembled", source, &lto);
        let bitcode = t.obj("user", user, &lto);
        let native = t.obj("user_native", user, &[]);
        for linker in [BALD, LLD] {
            let out = t.link(&[p(&assembled), p(&bitcode)], &["--export=run"], linker);
            assert_eq!(execute_with(&out, "e.run(1)", "{}"), 141, "{linker:?} {lto:?}");
        }
        for objects in [[&assembled, &native], [&native, &assembled]] {
            let out = t.link(&objects.map(|object| p(object)), &["--export=run"], BALD);
            assert_eq!(execute_with(&out, "e.run(1)", "{}"), 141, "{lto:?}");
        }
    }
}
