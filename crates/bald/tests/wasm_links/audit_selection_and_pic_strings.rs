//! Symbol selection, partial links and PIC data relocations that once
//! went wrong at link or run time.

use crate::harness::{BALD, TRAP_OR, W, execute};
use bald_test_support_wasm_objects::LINKERS;
use serde_json::json;

/// A non-local symbol defined only in a discarded COMDAT copy becomes an
/// undefined symbol with the same binding, as in wasm-ld: here weak, so a
/// call to it traps and its address is zero. It is not a link error.
#[test]
fn symbols_only_in_a_discarded_comdat_copy_become_undefined() {
    let Some(t) = W::new() else { return };
    let a = t.asm("kept", ".section .text.f,\"G\",@,grp\n.globl f\n.weak f\nf:\n  .functype f () -> (i32)\n  i32.const 1\n  end_function\n\
         .section .text.ta,\"\",@\n.globl ta\nta:\n  .functype ta () -> (i32)\n  call f\n  end_function\n");
    let b = t.asm("dropped", ".section .text.f,\"G\",@,grp\n.globl f\n.weak f\nf:\n  .functype f () -> (i32)\n  i32.const 2\n  end_function\n\
         .section .text.g,\"G\",@,grp\n.globl g\n.weak g\ng:\n  .functype g () -> (i32)\n  i32.const 3\n  end_function\n\
         .section .rodata.y,\"G\",@,grp\n.globl y\n.weak y\n.type y,@object\ny:\n  .int32 7\n  .size y, 4\n\
         .section .text.tb,\"\",@\n.globl tb\ntb:\n  .functype tb () -> (i32)\n  call g\n  end_function\n\
         .section .text.tc,\"\",@\n.globl tc\ntc:\n  .functype tc () -> (i32)\n  i32.const y\n  end_function\n");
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
    let other = t.cc("other", "int other(void){ return 0; }");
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
    let m0 = t.cc("m0", "int x(void); int s0(void){ return x(); } __attribute__((noinline)) int s4(void){ return 1; }");
    let m1 = t.cc("m1", "int s0(void); __attribute__((weak,noinline)) int s4(int a){ return 2; } int t1(void){ return s0()*100+s4(3); }");
    let m2 = t.cc("m2", "int s4(void); int x(void){ return 0; } int t2(void){ return s4()*100; }");
    let lib = t.archive("lib.a", &[m0, m2]);
    t.compare(
        &[lib, m1],
        &["--no-entry", "--export=t1", "--export=t2"],
        &format!("[{TRAP_OR}(e.t1),{TRAP_OR}(e.t2)]"),
        json!([2, "trap"]),
    );
}

/// In a shared library a data relocation against an exported symbol in a
/// merged string segment goes through its GOT.mem entry: the stored
/// pointer is the GOT value plus the addend, not plus the symbol's pooled
/// address again. Padding keeps the pool off address zero.
#[test]
fn pic_data_relocations_to_exported_merged_strings_add_only_the_addend() {
    let Some(t) = W::new() else { return };
    let pad = t.asm("pad", ".section .rodata.pad,\"\",@\n.globl pad\n.type pad,@object\npad:\n  .int32 0x11111111\n  .int32 0x22222222\n  .size pad, 8\n");
    let strings = t.asm(
        "strings",
        ".section .rodata.str1.1,\"S\",@\n.globl gstr\n.type gstr,@object\ngstr:\n  .asciz \"hello\"\n  .size gstr, 6\n\
         .section .data.ptr,\"\",@\n.globl ptr\n.type ptr,@object\n.p2align 2\nptr:\n  .int32 gstr+1\n  .size ptr, 4\n\
         .globl ptr0\n.type ptr0,@object\n.p2align 2\nptr0:\n  .int32 gstr\n  .size ptr0, 4\n",
    );
    let get = t.obj(
        "get",
        "extern const char *ptr, *ptr0; int get(void){ return ptr[0]*1000 + ptr0[0]; }",
        &["-fPIC", "-fvisibility=default"],
    );
    for linker in LINKERS {
        let out = t.link(&[&pad, &strings, &get], &["--experimental-pic", "--shared"], linker);
        assert_eq!(t.shared(&out, "[a.get(),b.get()]"), json!([101104, 101104]), "{linker:?}");
    }
}

/// A hidden weak undefined function whose address is only stored in data
/// is null in PIC output, as in a static link; the data relocation needs
/// no stub. (wasm-ld 23 crashes on this input.)
#[test]
fn pic_data_addresses_of_hidden_weak_undefined_functions_are_null() {
    let Some(t) = W::new() else { return };
    let obj = t.obj(
        "hidden_weak",
        "__attribute__((weak, visibility(\"hidden\"))) int hwfn(int);\n\
         int (*fps[])(int) = { hwfn };\nint is_null(void){ return fps[0] == 0; }",
        &["-fPIC", "-fvisibility=default"],
    );
    let out = t.link(std::slice::from_ref(&obj), &["--experimental-pic", "--shared"], BALD);
    assert_eq!(t.shared(&out, "[a.is_null(),b.is_null()]"), json!([1, 1]));
    let pie =
        t.link(&[obj], &["--experimental-pic", "--pie", "--import-memory", "--no-entry", "--export=is_null"], BALD);
    assert_eq!(t.shared(&pie, "[a.is_null()]"), json!([1]));
}

/// Legacy objects encode `call_indirect` table 0 in one byte with no
/// table-number relocation, so the function table must stay at index 0.
/// A partial link of such an object beside a reference-types table must
/// keep that working in the final link, as the direct link does.
#[test]
fn partial_links_keep_legacy_call_indirect_on_the_function_table() {
    let Some(t) = W::new() else { return };
    let legacy = crate::symbol_order_neighbours::compile_legacy(
        t.dir(),
        "legacy",
        "static int dbl(int x){return 2*x;}\nstatic int tri(int x){return 3*x;}\n\
         int (*volatile fp[2])(int)={dbl,tri};\nint test(int i){ return fp[i&1](i); }",
    );
    let table = t.obj(
        "table",
        "static __externref_t table[0];\nint tsz(void){ return __builtin_wasm_table_size(table); }",
        &["-mreference-types"],
    );
    let flags = ["--no-entry", "--export=test", "--export=tsz"];
    let direct = t.link_named(&[&legacy, &table], &flags, BALD, "direct.wasm");
    assert_eq!(execute(&direct, "[e.test(3),e.tsz()]"), json!([9, 0]));
    let partial = t.partial(&[&legacy, &table], &[], BALD);
    let via = t.link_named(&[partial], &flags, BALD, "via-partial.wasm");
    assert_eq!(execute(&via, "[e.test(3),e.tsz()]"), json!([9, 0]));
}

/// A definition that only meets a non-primary signature variant does not
/// fill it, and the name still extracts a later member. `main` calls
/// `s1()` and `s3`. `s3` pulls in `a3`, whose weak `s1(int)` becomes the
/// primary variant. `a3`'s `s0` pulls in `a4`, whose weak `s1()` matches the
/// `()` variant, but wasm-ld checks replacement against the defined primary,
/// so `s1()` stays undefined and extracts `l1` from its `--start-lib` group.
/// From `fuzz-resolution-wasm` seed 1081.
#[test]
fn unfilled_signature_variants_still_extract_lazy_members() {
    let Some(t) = W::new() else { return };
    let main = t.obj("main", "int s3(void); int s1(void);\nint run(void){ return s3() + s1(); }", &[]);
    let a3 = t.obj(
        "a3",
        "__attribute__((weak)) int s1(int x){ return 30; }\nint s0(void);\nint s3(void){ return s0(); }",
        &[],
    );
    let a4 = t.obj("a4", "__attribute__((weak)) int s1(void){ return 40; }\nint s0(void){ return 0; }", &[]);
    let l1 = t.obj("l1", "__attribute__((weak)) int s1(void){ return 10; }", &[]);
    let lib = t.archive("lib.a", &[a3, a4]);
    let l1 = l1.to_str().unwrap().to_owned();
    t.compare(
        &[main.to_str().unwrap(), lib.to_str().unwrap(), "--start-lib", &l1, "--end-lib"],
        &["--no-entry", "--export=run"],
        &format!("[{TRAP_OR}(e.run)]"),
        json!([10]),
    );
}

/// When wasm-ld's parse order moves objects, each recorded definition
/// follows its own object only. `b` extracts `a` from its `--start-lib`
/// group, so wasm-ld lays `a` out first and `b`, `c` one place later.
/// `b`'s kept `i0` and `c`'s discarded copy share a symbol index, so after
/// `b`'s definition moved into `c`'s old place it must not move again into
/// the discarded copy. From `fuzz-resolution-wasm` seed 20800000798.
#[test]
fn moved_definitions_do_not_follow_a_discarded_copy_into_a_later_object() {
    let Some(t) = W::with(&["clang++"]) else { return };
    let cxx = ["--target=wasm32", "-O1"];
    let a = t.compile_with(
        "clang++",
        "a.cc",
        "extern \"C\" __attribute__((weak)) int d = 1;\n\
         inline __attribute__((noinline)) int i0() { return 10; }\n\
         extern \"C\" int t0() { return i0(); }\n",
        &cxx,
    );
    let b = t.compile_with(
        "clang++",
        "b.cc",
        "extern \"C\" int d;\n\
         inline __attribute__((noinline)) int i0() { return 20; }\n\
         extern \"C\" int t1() { return d + i0(); }\n",
        &cxx,
    );
    let c = t.compile_with(
        "clang++",
        "c.cc",
        "extern \"C\" int t3() { return 3; }\n\
         inline __attribute__((noinline)) int i0() { return 30; }\n\
         extern \"C\" int t2() { return i0() + 1; }\n",
        &cxx,
    );
    let a = a.to_str().unwrap().to_owned();
    t.compare(
        &["--start-lib", &a, "--end-lib", b.to_str().unwrap(), c.to_str().unwrap()],
        &["--no-entry", "--export=t1", "--export=t2"],
        "[e.t1(),e.t2()]",
        json!([21, 21]),
    );
}
