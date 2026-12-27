//! PPC64 ELFv1 calls load all three descriptor words, even with compact .opd input.
use bald_test_support_host_tools::asm_links::AsmLinks;

#[test]
fn last_compact_descriptor_has_a_readable_environment_after_partial_link() {
    let Some(t) = AsmLinks::ready(&["clang", "llvm-objcopy"], false) else { return };
    let object = t.obj_for(
        "calls",
        "powerpc64-linux-gnu",
        &[],
        r#"
        .abiversion 1
        .section .opd,"aw",@progbits
        .p2align 3
        .globl _start, f
        .type _start,@function
        .type f,@function
_start: .quad begin, .TOC.@tocbase
f:      .quad body, .TOC.@tocbase
        .text
begin:  bl f
        nop
body:   blr
        .data
        .quad f
"#,
    );
    let ld = t.bald("ld.bfd");
    t.link_to_ok(&ld, "partial.o", &["-r", &object], false);
    // Without a third word, ld r11,16(r9) through the stored pointer reads
    // the first eight bytes of the next, unmapped page.
    t.write(
        "end.ld",
        "SECTIONS { .text 0x10000000 : { *(.text) } .got 0x10020000 : { *(.got) }
         .data : { *(.data) } .opd 0x1003ffe0 : { *(.opd) } }",
    );
    t.link_ok(&ld, &["-static", "-e", "_start", "-T", "end.ld", "partial.o"]);
    let opd = t.dump(".opd");
    assert_eq!(t.dump(".text")[..4], 0x48000009_u32.to_be_bytes());
    assert_eq!(t.dump(".data"), 0x1003fff0_u64.to_be_bytes());
    assert_eq!(opd[16..24], 0x10000008_u64.to_be_bytes());
    assert_eq!(opd[24..32], opd[8..16]);
    assert_eq!(opd.get(32..40), Some([0; 8].as_slice()));
}
