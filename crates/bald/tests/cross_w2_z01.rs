#![cfg(target_os = "linux")]

use bald_test_support_base::elf_core::TestDir;
use bald_test_support_base::elf_tools::{bald_ok, clang_object, read_at_va, sym_addr};

#[test]
fn s390x_inert_relocations_do_not_split_tls_calls() {
    let Some(t) = TestDir::requiring(&["clang"], "clang required for s390x TLS objects") else {
        return;
    };
    let flags = &["--target=s390x-linux-gnu"];
    let provider = clang_object(
        &t.path("provider.c"),
        "__thread int ext = 22; void __tls_get_offset(void) {}",
        &["--target=s390x-linux-gnu", "-fPIC"],
    );
    let library = t.path("provider.so");
    bald_ok(&library, &["-shared"], &[&provider]);
    let calls = clang_object(
        &t.path("calls.s"),
        r#"
.text
.globl _start
_start:
.reloc ., R_390_TLS_GDCALL,ext
.reloc ., R_390_NONE,0
brasl %r14,__tls_get_offset@PLT
.reloc ., R_390_TLS_LDCALL,local
.reloc ., R_390_NONE,0
brasl %r14,__tls_get_offset@PLT
brasl %r14,__tls_get_offset@PLT
.section .tdata,"awT",@progbits
local: .long 33
.data
.quad ext@tlsgd
.quad local@tlsldm
.quad local@dtpoff
"#,
        flags,
    );
    for flavor in ["ld.bfd", "ld.lld"] {
        for mode in ["-pie", "-shared"] {
            let image = t.path("image");
            bald_ok(&image, &["-flavor", flavor, mode], &[&calls, &library]);
            let code = read_at_va(&image, sym_addr(&image, "_start"), 18);
            // The PLT displacement would overwrite the last four bytes of LG or BRCL.
            if mode == "-pie" {
                assert_eq!(code[..6], [0xe3, 0x22, 0xc0, 0, 0, 4]);
                assert_eq!(code[6..12], [0xc0, 4, 0, 0, 0, 0]);
            }
            // An unmarked call and every DSO call still need a displacement.
            for call in code[if mode == "-pie" { 12 } else { 0 }..].as_chunks::<6>().0 {
                assert_eq!(call[..2], [0xc0, 0xe5]);
                assert_ne!(call[2..], [0; 4]);
            }
        }
    }
}
