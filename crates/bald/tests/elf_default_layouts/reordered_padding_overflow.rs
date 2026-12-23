#![cfg(target_os = "linux")]
//! A new order of the inputs can need padding that no longer fits in 64
//! bits. LLD 18 then wraps the size to 4 bytes and writes overlapping symbols.

use bald_test_support_host_tools::asm_links::AsmLinks;

#[test]
fn an_order_whose_padding_overflows_is_an_error() {
    let Some(t) = AsmLinks::ready(&["clang"], true) else { return };
    let object = t.obj(
        "huge",
        ".globl a, b, c\n\
         .section .bss.c,\"aw\",@nobits\n.balign 64\nc: .zero 4\n\
         .section .bss.b,\"aw\",@nobits\nb: .zero 0x7ffffffffffffff0\n\
         .section .bss.a,\"aw\",@nobits\na: .zero 0x7fffffffffffffff\n.zero 1\n",
    );
    t.write("order", "a\nb\nc\n");
    let order = format!("--symbol-ordering-file={}", t.path("order").display());
    t.link_fails(&t.bald("ld.lld"), &["entry.o", &object, &order], ".bss: output section alignment overflows u64");
}
