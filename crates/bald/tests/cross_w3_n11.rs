#![cfg(target_os = "linux")]

use bald_test_support_base::elf_core::TestDir;
use bald_test_support_base::elf_tools::{bald_ok, clang_object, readelf_stdout, tools_available};

#[test]
fn resolver_loaded_in_another_section_needs_a_tls_index() {
    if !tools_available(&["clang", "readelf"]) {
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
        y: .long 37
        "#,
        flags,
    );
    let lib = t.path("lib.so");
    bald_ok(&lib, &["-shared"], &[&provider]);
    for direct in [false, true] {
        let (load, call) = if direct {
            ("", "bl __tls_get_addr(y@tlsgd)\nnop")
        } else {
            (
                ".reloc ., R_PPC64_GOT16_DS, __tls_get_addr\nld 30,0(2)",
                "std 2,24(1)\nmr 12,30\nmtctr 12\nbctrl\nld 2,24(1)",
            )
        };
        // The marked x call must not authorize rewriting y. A dead resolver
        // load elsewhere must not prevent relaxation of the direct control.
        let obj = clang_object(
            &t.path("split.s"),
            &format!(
                r#".abiversion 2
                .section .text.load,"ax"
                .globl _start
                _start: {load}
                b use
                .section .text.use,"ax"
                use:
                addi 3,2,x@got@tlsgd
                bl __tls_get_addr(x@tlsgd)
                nop
                addi 3,2,y@got@tlsgd
                {call}
                .section .text.dead,"ax"
                .reloc ., R_PPC64_GOT16_DS, __tls_get_addr
                ld 12,0(2)
                .section .tdata,"awT",@progbits
                x: .long 1
                "#
            ),
            flags,
        );
        for flavor in ["ld.bfd", "ld.lld"] {
            for gc in ["--no-gc-sections", "--gc-sections"] {
                let exe = t.path("pie");
                bald_ok(&exe, &["-flavor", flavor, "-pie", gc], &[&obj, &lib]);
                let relocs = readelf_stdout(&["-Wr"], &exe);
                let has = |kind: &str, name: &str| {
                    relocs.lines().any(|l| l.contains(kind) && l.split_whitespace().any(|s| s == name))
                };
                assert_eq!(has("R_PPC64_DTPMOD64", "y"), !direct, "{flavor} {gc}: {relocs}");
                assert_eq!(has("R_PPC64_DTPREL64", "y"), !direct, "{flavor} {gc}: {relocs}");
                assert_eq!(has("R_PPC64_TPREL64", "y"), direct, "{flavor} {gc}: {relocs}");
                assert_eq!(
                    has("R_PPC64_GLOB_DAT", "__tls_get_addr"),
                    !direct || gc == "--no-gc-sections",
                    "{flavor} {gc}: {relocs}"
                );
            }
        }
    }
}
