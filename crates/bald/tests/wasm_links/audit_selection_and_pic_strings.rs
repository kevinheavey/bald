//! Symbol selection, partial links and PIC data relocations that once
//! went wrong at link or run time.

use crate::harness::{TRAP_OR, W};
use serde_json::json;

/// A non-local symbol defined only in a discarded COMDAT copy becomes an
/// undefined symbol with the same binding, as in wasm-ld: here weak, so a
/// call to it traps and its address is zero. It is not a link error.
#[test]
fn symbols_only_in_a_discarded_comdat_copy_become_undefined() {
    let Some(t) = W::new() else { return };
    let a = t.assembled(
        "kept",
        ".section .text.f,\"G\",@,grp\n.globl f\n.weak f\nf:\n  .functype f () -> (i32)\n  i32.const 1\n  end_function\n\
         .section .text.ta,\"\",@\n.globl ta\nta:\n  .functype ta () -> (i32)\n  call f\n  end_function\n",
        &[],
    );
    let b = t.assembled(
        "dropped",
        ".section .text.f,\"G\",@,grp\n.globl f\n.weak f\nf:\n  .functype f () -> (i32)\n  i32.const 2\n  end_function\n\
         .section .text.g,\"G\",@,grp\n.globl g\n.weak g\ng:\n  .functype g () -> (i32)\n  i32.const 3\n  end_function\n\
         .section .rodata.y,\"G\",@,grp\n.globl y\n.weak y\n.type y,@object\ny:\n  .int32 7\n  .size y, 4\n\
         .section .text.tb,\"\",@\n.globl tb\ntb:\n  .functype tb () -> (i32)\n  call g\n  end_function\n\
         .section .text.tc,\"\",@\n.globl tc\ntc:\n  .functype tc () -> (i32)\n  i32.const y\n  end_function\n",
        &[],
    );
    t.compare(
        &[a, b],
        &["--no-entry", "--export=ta", "--export=tb", "--export=tc"],
        &format!("[e.ta(),{TRAP_OR}(e.tb),e.tc()]"),
        json!([1, "trap", 0]),
    );
}

/// wasm-ld claims an archive member's COMDATs when it starts parsing the
/// member. `t2` extracts `m2` first; `m2`'s reference to `s2` then extracts
/// `m0`, whose `i1` copy is discarded, while weak `w` binds to `m2`'s
/// definition. The archive lists the members in the order wasm-ld finishes
/// them.
#[test]
fn comdats_follow_wasm_ld_parse_order_of_nested_archive_members() {
    let Some(t) = W::with(&["clang++"]) else { return };
    let cxx = ["--target=wasm32", "-O1"];
    let m0 = t.compile_with(
        "clang++",
        "m0.cc",
        "extern \"C\" int s2(void){ return 1; }\n\
         extern \"C\" __attribute__((weak)) int w(void){ return 10; }\n\
         inline __attribute__((noinline)) int i1(){ return 10; }\n\
         extern \"C\" int t0(void){ return i1()*1000+w(); }\n",
        &cxx,
    );
    let m2 = t.compile_with(
        "clang++",
        "m2.cc",
        "extern \"C\" int s2(void);\n\
         extern \"C\" __attribute__((weak)) int w(void){ return 30; }\n\
         inline __attribute__((noinline)) int i1(){ return 30; }\n\
         extern \"C\" int t2(void){ return i1()*1000+w(); }\n\
         extern \"C\" int u2(void){ return s2(); }\n",
        &cxx,
    );
    let other = t.obj("other", "int other(void){ return 0; }", &[]);
    let lib = t.archive("lib.a", &[m0, m2]);
    t.compare(&[other, lib], &["--no-entry", "--export=t0", "--export=t2"], "[e.t0(),e.t2()]", json!([30030, 30030]));
}

/// Signature variants are numbered in wasm-ld's encounter order: `m1`
/// defines weak `s4(int)`, its `s0` extracts `m0` with a strong `s4()`,
/// and `m0`'s `x` extracts `m2`, which calls `s4()`. wasm-ld keeps the
/// first defined variant, `m1`'s, so `t1` returns 2 and `t2` traps.
#[test]
fn signature_variants_follow_wasm_ld_order_of_nested_extractions() {
    let Some(t) = W::new() else { return };
    let m0 = t.obj(
        "m0",
        "int x(void); int s0(void){ return x(); } __attribute__((noinline)) int s4(void){ return 1; }",
        &[],
    );
    let m1 = t.obj(
        "m1",
        "int s0(void); __attribute__((weak,noinline)) int s4(int a){ return 2; } int t1(void){ return s0()*100+s4(3); }",
        &[],
    );
    let m2 = t.obj("m2", "int s4(void); int x(void){ return 0; } int t2(void){ return s4()*100; }", &[]);
    let lib = t.archive("lib.a", &[m0, m2]);
    t.compare(
        &[lib, m1],
        &["--no-entry", "--export=t1", "--export=t2"],
        &format!("[{TRAP_OR}(e.t1),{TRAP_OR}(e.t2)]"),
        json!([2, "trap"]),
    );
}
