#![cfg(target_os = "linux")]

use bald_test_support_base::elf_core::TestDir;
use bald_test_support_base::elf_tools::{bald_ok, clang_object, read_at_va, sym_addr};

const TARGET: &[&str] = &["--target=s390x-linux-gnu"];

#[test]
fn s390x_relaxed_local_dynamic_offsets_share_one_base() {
    let Some(t) = TestDir::with_tools(&["clang", "llvm-nm"]) else { return };
    let obj = clang_object(
        &t.path("pair.s"),
        r#"
.section .tdata,"awT",@progbits
.balign 16
.quad 0
a: .quad 11,0
b: .quad 33
.data
.globl pair
pair:
.quad a@tlsldm
.reloc ., R_390_TLS_LDO32, a-2147483624
.long 0
.reloc ., R_390_TLS_LDO32, b+2147483647
.long 0
.quad a@dtpoff
"#,
        TARGET,
    );
    for flavor in ["ld.bfd", "ld.lld"] {
        let image = t.path("image");
        bald_ok(&image, &["-flavor", flavor, "-pie", "-e", "0"], &[&obj]);
        let data = read_at_va(&image, sym_addr(&image, "pair"), 24);
        let base = i64::from_be_bytes(data[..8].try_into().unwrap());
        // LGF sign-extends each word before the program adds the common base.
        // In this 32-byte block a and b are 24 and 8 bytes below TP.
        let offset = |i| base + i64::from(i32::from_be_bytes(data[i..i + 4].try_into().unwrap()));
        assert_eq!(offset(8), i64::from(i32::MIN));
        assert_eq!(offset(12), i64::from(i32::MAX) - 8);
        assert_eq!(base + i64::from_be_bytes(data[16..].try_into().unwrap()), -24);
    }
}

#[test]
fn s390x_local_dynamic_cannot_use_another_dsos_tls() {
    let Some(mut t) = TestDir::with_tools(&["clang"]) else { return };
    let provider =
        clang_object(&t.path("provider.s"), ".section .tdata,\"awT\",@progbits\n.globl ext\next: .quad 44\n", TARGET);
    let library = t.path("provider.so");
    bald_ok(&library, &["-shared"], &[&provider]);
    t.objects.push(clang_object(
        &t.path("consumer.s"),
        r#"
.section .tdata,"awT",@progbits
local: .quad 11
.data
.globl ext
.type ext,@tls_object
.quad local@tlsldm
.reloc ., R_390_TLS_LDO32, ext
.long 0
"#,
        TARGET,
    ));
    t.objects.push(library);
    for flavor in ["ld.bfd", "ld.lld"] {
        let (_, out) = t.link(&["-flavor", flavor, "-shared"]);
        let err = String::from_utf8_lossy(&out.stderr);
        assert!(!out.status.success() && err.contains("unresolvable R_390_TLS_LDO32"), "{flavor}: {err}");
    }
}
