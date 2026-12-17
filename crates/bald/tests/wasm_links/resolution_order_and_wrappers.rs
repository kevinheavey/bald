//! Symbols wasm-ld binds as it meets them (archive extraction order,
//! signature variants, wrappers of linker-made functions and of weak
//! declarations, archive `.imports` names), and module sections LLVM's
//! readers must accept, compared with wasm-ld.

use crate::harness::{BALD, LLD, W, clang_at_least, execute_with, listing, p, read, wasm_sections};
use serde_json::json;

const PRINT: &str = "{env:{print_i:()=>0}}";

/// `--wrap=__wasm_call_ctors`: the wrapper's `__real___wasm_call_ctors` is
/// the function the link makes, which runs the constructors.
#[test]
fn wrapping_the_constructor_function_reaches_the_constructors() {
    let Some(t) = W::new() else { return };
    let main = t.obj(
        "ctor_main",
        "extern void print(int);\nextern void __wasm_call_ctors(void);\n\
         __attribute__((constructor)) static void ct(void){print(100);}\n\
         void _start(void){ __wasm_call_ctors(); print(1); }",
        &[],
    );
    let wrapper = t.obj(
        "ctor_wrap",
        "extern void print(int);\nextern void __real___wasm_call_ctors(void);\n\
         void __wrap___wasm_call_ctors(void){ print(-1); __real___wasm_call_ctors(); print(-2); }",
        &[],
    );
    let imports = "{env:{print:x=>(globalThis.out=globalThis.out||[]).push(x)}}";
    for linker in [BALD, LLD] {
        let out =
            t.link(&[&main, &wrapper], &["--wrap=__wasm_call_ctors", "--allow-undefined", "--export=_start"], linker);
        assert_eq!(execute_with(&out, "(e._start(),globalThis.out)", imports), json!([-1, 100, -2, 1]), "{linker:?}");
    }
}

/// wasm-ld adds a wrapper as a strong undefined symbol, so a weak
/// declaration of a missing `__wrap_f` is imported rather than null.
#[test]
fn a_missing_wrapper_declared_weak_is_imported() {
    let Some(t) = W::new() else { return };
    let caller = t.obj(
        "weak_wrap",
        "extern void print_i(int);\n__attribute__((weak)) int __wrap_f(int x);\n\
         int run(void){ int (*volatile p)(int) = __wrap_f; return (p != 0) * 100 + __wrap_f(3); }",
        &[],
    );
    let definition = t.obj("weak_wrap_f", "int f(int x){ return 100; }", &[]);
    let imports = "{env:{print_i:()=>0,__wrap_f:x=>x*3}}";
    for linker in [BALD, LLD] {
        let flags = ["--wrap=f", "--no-entry", "--export=run", "--allow-undefined"];
        let out = t.link(&[&caller, &definition], &flags, linker);
        assert_eq!(execute_with(&out, "e.run()", imports), 109, "{linker:?}");
    }
}

/// Names in an archive's `.imports` file may stay undefined whatever their
/// kind: data reads address 0, as with `--allow-undefined-file`.
#[test]
fn archive_import_files_allow_undefined_data() {
    let Some(t) = W::new() else { return };
    let member = t.obj("imports_member", "extern int js_data;\nint lib_d(void){ return js_data; }", &[]);
    t.llvm_ar(&["rcs", "libimports.a", p(&member)]);
    std::fs::write(t.path("libimports.imports"), "js_data\n").unwrap();
    let [bald, lld] = [BALD, LLD].map(|linker| {
        let out = t.link(&["libimports.a"], &["--no-entry", "--export=lib_d"], linker);
        (listing(&out), execute_with(&out, "e.lib_d()", "{}"))
    });
    assert_eq!(bald, lld);
}

/// wasm-ld meets `k`'s definition in the member it extracts first, before
/// the earlier member whose reference spells another import name, so that
/// reference binds to the definition unchecked.
#[test]
fn import_names_are_checked_in_extraction_order() {
    let Some(t) = W::new() else { return };
    let root = t.obj(
        "order_root",
        "extern void print_i(int);\n\
         __attribute__((import_module(\"m2\"), import_name(\"x\"), weak)) int k(int x);\nint need_c(void);\n\
         int run(void){ int (*volatile p)(int) = k; return need_c() + (p ? p(5) : -1); }",
        &[],
    );
    let late = t.obj(
        "order_late",
        "__attribute__((import_module(\"m2\"), import_name(\"k\"))) int k(int x);\nint h(void){ return k(3); }",
        &[],
    );
    let first =
        t.obj("order_first", "int h(void);\nint k(int x){ return x+30; }\nint need_c(void){ return h(); }", &[]);
    t.llvm_ar(&["rcs", "liborder.a", p(&late), p(&first)]);
    for linker in [BALD, LLD] {
        let flags = ["--no-entry", "--export=run", "--allow-undefined"];
        let out = t.link(&[p(&root), "liborder.a"], &flags, linker);
        assert_eq!(execute_with(&out, "e.run()", PRINT), 68, "{linker:?}");
    }
}

/// A function's address taken before its only definition, whose type
/// differs from the first direct call's, is the trapping variant's: null.
/// Met after the definition, it is the definition's.
#[test]
fn addresses_met_before_a_mismatched_definition_are_null() {
    let Some(t) = W::new() else { return };
    let call = t.obj("sig_call", "int f(long long x);\nint call_f(void){ return f(3); }", &[]);
    let address = t.obj(
        "sig_address",
        "int f(long long x);\nint run(void){ int (*volatile p)(long long) = f; return p ? 1 : -1; }",
        &[],
    );
    let definition = t.obj("sig_definition", "int f(void){ return 31; }", &[]);
    for (inputs, expected) in [([&call, &address, &definition], -1), ([&call, &definition, &address], 1)] {
        for linker in [BALD, LLD] {
            let flags = ["--no-entry", "--export=run", "--export=call_f"];
            let out = t.link(&inputs, &flags, linker);
            assert_eq!(execute_with(&out, "e.run()", "{}"), expected, "{linker:?} {inputs:?}");
        }
    }
}

/// Without `ref.func`, objects with the GC feature need no declarative
/// element segment, which LLVM's readers reject in a module without a table.
#[test]
fn gc_featured_objects_without_function_references_declare_none() {
    let Some(t) = W::new() else { return };
    let Some(clang) = clang_at_least(22) else { return };
    let object = t.obj_with(&clang, "declare_none", "int fd(void){return 2;}", &["-mcpu=bleeding-edge", "-g"]);
    for flags in [&["-r"][..], &["--no-entry", "--export=fd"]] {
        let elements = [BALD, LLD].map(|linker| {
            let out = t.link(&[&object], flags, linker);
            wasm_sections(&read(&out)).iter().any(|(id, _)| *id == 9)
        });
        assert_eq!(elements, [false, false], "{flags:?}");
    }
}
