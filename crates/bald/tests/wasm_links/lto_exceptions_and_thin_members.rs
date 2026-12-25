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

/// Clang's driver does not pass `-wasm-enable-eh` for `-fwasm-exceptions
/// -flto`, without which LLVM turns each `try` into calls that never catch.
/// Bald takes it from the bitcode's personality function, and still obeys an
/// explicit option; wasm-ld needs the option.
#[test]
fn lto_catches_wasm_exceptions_without_an_option() {
    skip_unless!(lto_helper());
    let Some(t) = W::new() else { return };
    let Some(clang) = clang_at_least(22) else { return };
    let source = "extern \"C\" int run(int x) {\n\
                    try { if (x > 1) __builtin_wasm_throw(0, (void *)1); return 5; } catch (...) { return 7; } }";
    let runtime = "struct { long a[8]; } __wasm_lpad_context;\n\
                   int __gxx_wasm_personality_v0() { return 0; }\n\
                   int _Unwind_CallPersonality(void *p) { return 0; }\n\
                   void *__cxa_begin_catch(void *p) { return p; }\nvoid __cxa_end_catch(void) {}\n\
                   __asm__(\".globl __cpp_exception\\n.tagtype __cpp_exception i32\\n__cpp_exception:\\n\");";
    let flags = ["--target=wasm32", "-O1", "-mexception-handling"];
    // As wasi-sdk 35's libunwind, whose LLVM calls another function for a
    // catch clause with a type.
    let typed = "int f(); extern \"C\" int run() { try { return f(); } catch (int) { return 7; } }";
    let other = runtime.replace("_Unwind_CallPersonality", "_Unwind_GetWasmLPadContext");
    let other = t.compile_with(&clang, "eh_other_runtime.c", &other, &flags);
    let runtime = t.compile_with(&clang, "eh_runtime.c", runtime, &flags);
    for (name, mode) in [("full", "-flto"), ("thin", "-flto=thin")] {
        let flags = ["--target=wasm32", "-O2", "-fwasm-exceptions", mode];
        let object = t.compile_with(&clang.replace("clang", "clang++"), &format!("eh_{name}.cc"), source, &flags);
        let out = t.link(&[&object, &runtime], &["--export=run"], BALD);
        assert_eq!(execute_with(&out, "e.run(1) * 10 + e.run(2)", "{}"), 57, "{name}");
        let off = ["--export=run", "-mllvm", "-wasm-enable-eh=false"];
        let out = t.link(&[&object, &runtime], &off, BALD);
        let caught = "(() => { try { return e.run(2); } catch { return 0; } })()";
        assert_eq!(execute_with(&out, caught, "{}"), 0, "{name}");
        let missing = t.path("missing.wasm");
        let object = t.compile_with(&clang.replace("clang", "clang++"), &format!("eh_typed_{name}.cc"), typed, &flags);
        let args = [p(&object), p(&other), "--no-entry", "--export=run", "-o", p(&missing)];
        let out = t.fail(BALD, &args);
        let expected = "undefined symbol: _Unwind_CallPersonality\n>>> referenced only by code that LTO generated";
        assert!(out.stderr.contains(expected), "{name}: {}", out.stderr);
    }
}

/// `--lto-partitions` leaves the list of used symbols in one partition; the
/// definitions the others hold, here a section's entries, are kept as well.
/// wasm-ld collects them.
#[test]
fn partitioned_lto_keeps_used_definitions() {
    skip_unless!(lto_helper());
    let Some(t) = W::new() else { return };
    let source = "#define E(n) __attribute__((used, section(\"list\"))) static int e##n = n;\n\
                  E(1) E(2) E(4) E(8) E(16) E(32) E(64) E(128)\n\
                  extern int __start_list[], __stop_list[];\n\
                  __attribute__((noinline)) int sum(int *p, int *q) {\n\
                    int t = 0; while (p != q) t += *p++; return t; }\n\
                  int run(void) { return sum(__start_list, __stop_list); }";
    let object = t.obj("used", source, &["-flto"]);
    for partitions in ["1", "2", "3", "8"] {
        let out = t.link(&[&object], &["--export=run", &format!("--lto-partitions={partitions}")], BALD);
        assert_eq!(execute_with(&out, "e.run()", "{}"), 255, "{partitions}");
    }
}

/// LLVM gives the function table no symbol in LTO code whose module has
/// file-scope assembly, which wasm-ld 23 rejects once there is another table.
#[test]
fn lto_links_a_second_table_beside_file_scope_assembly() {
    skip_unless!(lto_helper());
    let Some(t) = W::new() else { return };
    let Some(clang) = clang_at_least(22) else { return };
    let source = r#"
        static __externref_t T[0];
        int g(int x) { return x + 1; }
        int (*volatile p)(int) = g;
        int size(void) { return __builtin_wasm_table_size(T); }
        int grow(void) { return __builtin_wasm_table_grow(T, __builtin_wasm_ref_null_extern(), 3); }
        extern int j(int);
        __asm__(".globl j\n.type j,@function\nj:\n.functype j (i32) -> (i32)\nlocal.get 0\nend_function\n");
        int run(void) { grow(); return p(j(4)) * 10 + size(); }"#;
    for mode in ["-flto", "-flto=thin"] {
        let object = t.obj_with(&clang, &format!("tables{mode}"), source, &[mode, "-mreference-types"]);
        let out = t.link(&[&object], &["--export=run"], BALD);
        assert_eq!(execute_with(&out, "e.run()", "{}"), 53, "{mode}");
        // Partial output has the symbol, as every reader requires.
        let partial = t.path(&format!("tables{mode}.r.o"));
        t.run_ok(BALD, &["-r", p(&object), "-o", p(&partial)]);
        for linker in [BALD, LLD] {
            let out = t.link(&[&partial], &["--export=run"], linker);
            assert_eq!(execute_with(&out, "e.run()", "{}"), 53, "{mode} {linker:?}");
        }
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

/// LLVM 23 gives the functions of a module identifiers that an older
/// release's bitcode lacks. Leaving out such a module's copy of an inline
/// function, which another object defines first, writes its summary again.
#[test]
fn older_bitcode_loses_its_copy_of_an_inline_function() {
    skip_unless!(lto_helper());
    let Some(t) = W::new() else { return };
    let Some(newer) = clang_at_least(crate::harness::clang_major() + 1) else { return };
    let twice = "template<class T> __attribute__((noinline)) T twice(T x){ return x * 2; }\n";
    let first =
        format!("{twice}extern \"C\" int other(int); extern \"C\" int run(int x){{ return twice(x) + other(x); }}");
    let second = format!("{twice}extern \"C\" int other(int x){{ return twice(x) + 1; }}");
    for mode in ["-flto", "-flto=thin"] {
        let flags = ["--target=wasm32-unknown-unknown", "-O1", mode];
        let first = t.compile_with(&newer, "inline_first.cpp", &first, &flags);
        let second = t.compile("inline_second.cpp", &second, &flags);
        for objects in [[&first, &second], [&second, &first]] {
            for linker in [BALD, LLD] {
                let out = t.link(&objects, &["--export=run"], linker);
                assert_eq!(execute_with(&out, "e.run(10)", "{}"), 41, "{linker:?} {mode}");
            }
        }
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
