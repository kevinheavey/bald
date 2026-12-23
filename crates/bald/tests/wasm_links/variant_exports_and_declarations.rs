//! Exports and imports of names with signature variants, a missing --wrap
//! wrapper, and debug references wasm-ld accepts: compared with wasm-ld.

use crate::harness::{BALD, LLD, W, execute, execute_with, listing, p};

/// The variant that holds a name keeps its `export_name`, as in wasm-ld,
/// when it is the one the link selects.
#[test]
fn the_selected_variant_keeps_its_export_name() {
    let Some(t) = W::new() else { return };
    let first = t.obj("variant_bw", "__attribute__((weak,export_name(\"h_x\"))) int h(int x){ return x+7; }", &[]);
    let other = t.obj("variant_d", "__attribute__((weak)) int h(void){ return 9; }", &[]);
    let last = t.obj("variant_e", "__attribute__((weak)) int h(int x){ return x+8; }", &[]);
    let results = [BALD, LLD].map(|linker| {
        let out = t.link(&[p(&first), p(&other), p(&last)], &[], linker);
        assert_eq!(listing(&out).1, ["h_x", "memory"], "{linker:?}");
        execute(&out, "e.h_x(1)")
    });
    assert_eq!(results[0], 8);
    assert_eq!(results[0], results[1]);
}

/// A losing variant's `export_name` keeps nothing alive: wasm-ld roots
/// only the symbol that holds the name, so `k` is never needed.
#[test]
fn a_losing_variant_keeps_nothing_alive() {
    let Some(t) = W::new() else { return };
    let member =
        t.obj("variant_u0", "__attribute__((weak)) int f(void){ return 0; }\nint h(void){ return f()+2; }", &[]);
    let archive = t.archive("variant_u0.a", &[&member]);
    let exported = t.obj(
        "variant_u3",
        "int k(int x);\n__attribute__((weak,export_name(\"f_x\"))) int f(int x){ return k(2)+300; }",
        &[],
    );
    let [bald, lld] = [BALD, LLD].map(|linker| {
        let out = t.link(&[p(&archive), p(&exported)], &["--export-if-defined=h", "--allow-undefined"], linker);
        listing(&out)
    });
    assert!(bald.0.is_empty(), "{bald:?}");
    assert_eq!(bald, lld);
}

/// A missing --wrap wrapper is imported with the type of the first direct
/// call, even after a reference that only takes the address of another type.
#[test]
fn a_missing_wrapper_takes_the_called_type() {
    let Some(t) = W::new() else { return };
    let call = t.obj("wrap_call", "int h(void); int use_a(void){ return h(); }", &[]);
    let address = t.obj("wrap_address", "int h(int x); void* use_b(void){ return h; }", &[]);
    let flags = ["--export=use_a", "--export=use_b", "--allow-undefined", "--wrap=h"];
    for inputs in [[p(&call), p(&address)], [p(&address), p(&call)]] {
        let [bald, lld] = [BALD, LLD].map(|linker| listing(&t.link(&inputs, &flags, linker)));
        assert_eq!(bald, lld, "{inputs:?}");
    }
}

/// A reference to a TLS symbol from debug info alone is no TLS mismatch.
#[test]
fn debug_references_to_tls_symbols_link() {
    let Some(t) = W::new() else { return };
    let tls = t.obj("tls_def", "_Thread_local int tv = 42;", &["-matomics", "-mbulk-memory"]);
    let debug = t.assembled(
        "tls_debug",
        "\t.globl\tget\nget:\n\t.functype\tget () -> (i32)\n\ti32.const\t7\n\tend_function\n\
         \t.section\t.debug_info,\"\",@\n\t.int32\ttv\n",
        &["-matomics", "-mbulk-memory"],
    );
    let results =
        [BALD, LLD].map(|linker| execute(&t.link(&[p(&tls), p(&debug)], &["--export=get"], linker), "e.get()"));
    assert_eq!(results[0], 7);
    assert_eq!(results[0], results[1]);
}

/// An import keeps the spelling of the declaration whose type it takes: a
/// later direct call of another type respells it, as in wasm-ld.
#[test]
fn an_import_is_spelled_by_the_declaration_it_is_typed_by() {
    let Some(t) = W::new() else { return };
    let source = |attribute: &str| format!("{attribute} int g(int); void* use_a(void){{ return g; }}");
    let weak = t.obj("spell_weak", &source("__attribute__((weak,import_name(\"z\")))"), &[]);
    let module = t.obj("spell_module", &source("__attribute__((import_module(\"m1\")))"), &[]);
    let strong = t.obj("spell_strong", &source("__attribute__((import_name(\"z\")))"), &[]);
    let call = t.obj("spell_call", "int g(void); int use_b(void){ return g(); }", &[]);
    let named =
        t.obj("spell_named", "__attribute__((import_name(\"q\"))) int g(void); int use_b(void){ return g(); }", &[]);
    let flags = ["--export=use_a", "--export=use_b", "--allow-undefined"];
    for inputs in [[p(&weak), p(&call)], [p(&module), p(&call)], [p(&strong), p(&named)]] {
        let [bald, lld] = [BALD, LLD].map(|linker| listing(&t.link(&inputs, &flags, linker)));
        assert_eq!(bald, lld, "{inputs:?}");
    }
}

/// wasm-ld checks the import attributes of references it met before a
/// definition of another type, though they end up trapping stubs.
#[test]
fn import_attributes_are_checked_before_signature_stubs() {
    let Some(t) = W::new() else { return };
    let plain = t.obj("attr_plain", "int k(int); int use_a(void){ return k(1); }", &[]);
    let moved =
        t.obj("attr_moved", "__attribute__((import_module(\"m1\"))) int k(int); int use_b(void){ return k(2); }", &[]);
    let other = t.obj("attr_void", "void k(int x){}", &[]);
    for linker in [BALD, LLD] {
        let out = t.try_link(linker, &[p(&plain), p(&moved), p(&other)], &[], &t.path("attr.wasm"));
        assert!(
            out.failed() && out.stderr.contains("import module mismatch for symbol: k"),
            "{linker:?}: {}",
            out.stderr
        );
    }
}

/// --wrap redirects the references of the variant that holds the name. When
/// that variant loses to another signature, its references reach the wrapper
/// and the selected definition's stay unwrapped.
#[test]
fn wrap_redirects_the_primary_variant() {
    let Some(t) = W::new() else { return };
    let call = t.obj("wrapv_a", "int f(int); int use_a(void){ return f(3); }", &[]);
    let weak = t.obj("wrapv_b", "__attribute__((weak)) int f(int x){ return x+10; }", &[]);
    let other =
        t.obj("wrapv_c", "__attribute__((noinline)) int f(void){ return 77; } int use_c(void){ return f(); }", &[]);
    let wrapper = t.obj("wrapv_w", "int __real_f(int); int __wrap_f(int x){ return __real_f(x)+1000; }", &[]);
    let flags = ["--export=use_a", "--export=use_c", "--allow-undefined", "--wrap=f"];
    let (a, b, c, w) = (p(&call), p(&weak), p(&other), p(&wrapper));
    for inputs in [vec![&a, &b, &c], vec![&a, &c, &b], vec![&a, &b, &c, &w], vec![&a, &c, &b, &w]] {
        let [bald, lld] = [BALD, LLD].map(|linker| {
            let out = t.link(&inputs, &flags, linker);
            let call = "(()=>{try{return e.use_a()}catch(x){return 'trap'}})()";
            (listing(&out), execute_with(&out, call, "{env:{__wrap_f:x=>x+5000}}"))
        });
        assert_eq!(bald, lld, "{inputs:?}");
    }
}

/// wasm-ld meets an IR definition where its bitcode file is, untyped: a
/// weak definition of another type after it joins it instead of becoming a
/// variant, and LTO's code keeps the name.
#[test]
fn an_ir_definition_is_met_where_its_bitcode_is() {
    let Some(t) = W::new() else { return };
    let ir = t.obj("ir_def", "int f(int x){ return 100; }", &["-flto"]);
    let weak =
        t.obj("ir_weak", "__attribute__((weak)) int f(void){ return 300; }\nvoid* use_f_3(void){ return f; }", &[]);
    let call = t.obj("ir_call", "int f(int x);\nint use_f_2(void){ return f(3); }", &[]);
    let flags = ["--export=use_f_2", "--export=use_f_3"];
    let (ir, weak, call) = (p(&ir), p(&weak), p(&call));
    for inputs in [[&ir, &weak, &call], [&weak, &ir, &call], [&call, &weak, &ir], [&ir, &call, &weak]] {
        let [bald, lld] = [BALD, LLD].map(|linker| {
            let out = t.link(&inputs, &flags, linker);
            let call = "(()=>{try{return e.use_f_2()}catch(x){return 'trap'}})()";
            (listing(&out), execute(&out, call))
        });
        assert_eq!(bald, lld, "{inputs:?}");
    }
}

/// An undefined function has the visibility of the reference wasm-ld met
/// first: hidden there, its address needs no GOT.func import even where a
/// later reference is default.
#[test]
fn an_undefined_function_is_hidden_by_its_first_reference() {
    let Some(t) = W::new() else { return };
    let hidden = t.obj(
        "first_hidden",
        "__attribute__((visibility(\"hidden\"))) int f(int x); int use_b(void){ return f(3); }",
        &["-fPIC"],
    );
    let address = t.obj("then_default", "int f(int x); void* use_a(void){ return f; }", &["-fPIC"]);
    for pic in [&[][..], &["-pie", "--experimental-pic"]] {
        for inputs in [[p(&hidden), p(&address)], [p(&address), p(&hidden)]] {
            let flags = [pic, &["--unresolved-symbols=import-dynamic", "--export=use_a", "--export=use_b"]].concat();
            let [bald, lld] = [BALD, LLD].map(|linker| listing(&t.link(&inputs, &flags, linker)));
            assert_eq!(bald, lld, "{inputs:?} {pic:?}");
        }
    }
}

/// wasm-ld meets an IR reference to an unresolved function where its
/// bitcode file is: a default IR reference before a hidden native one
/// leaves the function visible, as the loader's to provide.
#[test]
fn ir_references_are_met_where_their_bitcode_is() {
    let Some(t) = W::new() else { return };
    let ir = t.obj("ir_default_k", "int k(int x); void* use_k(void){ return k; }", &["-flto"]);
    let hidden = t.obj(
        "native_hidden_k",
        "__attribute__((weak,visibility(\"hidden\"))) int k(int x); void* use_h(void){ return k; }",
        &["-fPIC"],
    );
    for inputs in [[p(&ir), p(&hidden)], [p(&hidden), p(&ir)]] {
        let flags = ["--no-entry", "--export-all", "--unresolved-symbols=import-dynamic"];
        let [bald, lld] = [BALD, LLD].map(|linker| listing(&t.link(&inputs, &flags, linker)));
        assert_eq!(bald, lld, "{inputs:?}");
    }
}

/// wasm-ld meets an IR reference to an unresolved function as a call: LTO's
/// call of another type cannot retype a native declaration, and LTO's code
/// that only takes the address still imports the function in PIC output.
#[test]
fn ir_references_are_calls() {
    let Some(t) = W::new() else { return };
    let ir_call = t.obj("ir_calls_g", "void g(int);\nint k(int x){ g(2); return 3; }", &["-flto"]);
    let address = t.obj("native_address_g", "int g(int);\nvoid* use_g(void){ return g; }", &[]);
    for inputs in [[p(&ir_call), p(&address)], [p(&address), p(&ir_call)]] {
        for linker in [BALD, LLD] {
            let flags = ["--export=k", "--export=use_g", "--allow-undefined"];
            let out = t.try_link(linker, &inputs, &flags, &t.path("ir_calls.wasm"));
            assert!(
                out.failed() && out.stderr.contains("function signature mismatch: g"),
                "{linker:?}: {}",
                out.stderr
            );
        }
    }
    let ir_address = t.obj("ir_address_k", "int k(int x);\nvoid* use_k(void){ return k; }", &["-flto", "-fPIC"]);
    let flags = ["-pie", "--experimental-pic", "--unresolved-symbols=import-dynamic", "--export=use_k"];
    let [bald, lld] = [BALD, LLD].map(|linker| listing(&t.link(&[p(&ir_address)], &flags, linker)));
    assert_eq!(bald, lld);
}

/// Under --unresolved-symbols=import-dynamic, a self-relative pointer to
/// unresolved data treats it as at address 0, as in wasm-ld: the loader is
/// not asked for data that no other relocation reaches.
#[test]
fn self_relative_pointers_import_no_data() {
    let Some(t) = W::new() else { return };
    let source = |binding: &str| {
        format!(
            "\t.text\n\t.globl\tget\n\t.type\tget,@function\nget:\n\t.functype\tget () -> (i32)\n\ti32.const\t0\n\
             \ti32.load\tx\n\tend_function\n{binding}\t.section\t.data.x,\"\",@\n\t.globl\tx\n\t.p2align\t2\nx:\n\
             \t.int32\twd+4-.\n\t.int32\t0\n\t.size\tx, 8\n"
        )
    };
    for (name, binding) in [("relative_weak", "\t.weak\twd\n"), ("relative_strong", "")] {
        let object = t.assembled(name, &source(binding), &[]);
        let flags = ["--export=get", "--unresolved-symbols=import-dynamic"];
        // R_WASM_MEMORY_ADDR_LOCREL_I32, then I64, which older assemblers do not write.
        for kind in [23, 27] {
            let mut bytes = std::fs::read(&object).unwrap();
            let record = bytes.windows(10).position(|window| window == b"reloc.DATA").unwrap() + 10 + 2;
            assert!(matches!(bytes[record], 23 | 27));
            bytes[record] = kind;
            std::fs::write(&object, bytes).unwrap();
            let [bald, lld] = [BALD, LLD].map(|linker| {
                let out = t.link(&[p(&object)], &flags, linker);
                (listing(&out), execute(&out, "e.get()"))
            });
            assert_eq!(bald, lld, "{name} {kind}");
        }
    }
}
