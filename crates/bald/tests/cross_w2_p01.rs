#![cfg(target_os = "linux")]

use bald_test_support_base::elf_core::TestDir;
use bald_test_support_base::elf_tools::{bald_ok, clang_object, read_at_va, readelf_stdout, sym_addr, tools_available};

#[test]
fn unmarked_resolver_calls_keep_the_tls_index_and_toc_restore() {
    if !tools_available(&["clang", "llvm-nm", "readelf"]) {
        return;
    }
    let t = TestDir::new();
    let flags = &["-target", "powerpc64le-linux-gnu"];
    let provider = clang_object(
        &t.path("provider.s"),
        r#".abiversion 2
        .text
        .globl __tls_get_addr
        .type __tls_get_addr,@function
        __tls_get_addr: blr
        .section .tdata,"awT",@progbits
        .globl y
        y: .long 2
        "#,
        flags,
    );
    let lib = t.path("lib.so");
    bald_ok(&lib, &["-shared"], &[&provider]);
    // The second call has no TLS marker. Even with an earlier marked call
    // the resolver needs a two-word tls_index, never an IE offset in r3.
    for call in [
        "bcl 20,31,__tls_get_addr\nnop",
        "std 2,24(1)\n.reloc ., R_PPC64_GOT16_DS, __tls_get_addr\nld 12,0(2)\nmtctr 12\nbctrl\nld 2,24(1)",
    ] {
        let obj = clang_object(
            &t.path("mixed.s"),
            &format!(
                r#".abiversion 2
            .text
            .globl _start
            _start:
            addi 3,2,x@got@tlsgd
            bl __tls_get_addr(x@tlsgd)
            nop
            addi 3,2,y@got@tlsgd
            {call}
            .section .tdata,"awT",@progbits
            x: .long 1
            "#
            ),
            flags,
        );
        for flavor in ["ld.bfd", "ld.lld"] {
            let exe = t.path("pie");
            bald_ok(&exe, &["-flavor", flavor, "-pie"], &[&obj, &lib]);
            let relocs = readelf_stdout(&["-Wr"], &exe);
            for kind in ["R_PPC64_DTPMOD64", "R_PPC64_DTPREL64"] {
                assert!(relocs.contains(kind), "{flavor} {call}: {relocs}");
            }
            let start = sym_addr(&exe, "_start");
            assert_eq!(read_at_va(&exe, start + 8, 4), 0xe8410018_u32.to_le_bytes());
        }
    }
}
