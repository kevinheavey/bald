#![cfg(target_os = "linux")]

use bald_test_support_host_tools::asm_links::AsmLinks;
use bald_test_support_host_tools::elf_image::Image;

/// A no-op relocation must not let the call overwrite the GD-to-LE low half.
#[test]
fn ppc32_tls_gd_call_ignores_intervening_none() {
    let Some(t) = AsmLinks::ready(&["clang"], false) else { return };
    let source = r#"
.text
.globl _start
_start:
    addi 3,30,tv@got@tlsgd
    .reloc .,R_PPC_TLSGD,tv
    .reloc .,R_PPC_NONE,0
    bl __tls_get_addr@plt
.globl __tls_get_addr
__tls_get_addr: blr
.section .tdata,"awT",@progbits
.space 16
.globl tv
.type tv,@tls_object
tv: .long 42
"#;
    let obj = t.obj_for("gd", "powerpc-linux-gnu", &[], source);
    t.link_to_ok(&t.bald("ld.lld"), "out", &["-no-pie", &obj], false);
    let image = Image::read(&t.path("out"));
    // addis r3,r2,0 followed by addi r3,r3,16-0x7000.
    assert_eq!(&image.contents(image.expect(".text"))[..8], &[0x3c, 0x62, 0, 0, 0x38, 0x63, 0x90, 0x10]);
}
