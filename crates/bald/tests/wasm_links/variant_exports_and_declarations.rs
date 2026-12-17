//! Exports and imports of names with signature variants, a missing --wrap
//! wrapper, and debug references wasm-ld accepts: compared with wasm-ld.

use crate::harness::{BALD, LLD, W, execute, listing, p};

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
