#![cfg(target_os = "linux")]

use bald_test_support_host_tools::asm_links::AsmLinks;
use bald_test_support_host_tools::elf_image::Image;

/// A later marked access to the same variable cannot authorize rewriting
/// the unmarked producer. Decode its GOT displacement and check the slot.
#[test]
fn ppc32_unmarked_tls_keeps_got_access() {
    let Some(t) = AsmLinks::ready(&["clang"], false) else { return };
    for (producer, plain, marked, opcode, slot) in [
        ("addi 3,30,tv@got@tlsgd", "bl __tls_get_addr", "bl __tls_get_addr(tv@tlsgd)", 0x387e, &[1, 0xffff_8010][..]),
        ("lwz 3,tv@got@tprel(30)", "add 3,3,2", "add 3,3,tv@tls", 0x807e, &[0xffff_9010][..]),
    ] {
        let source = format!(
            r#"
.text
.globl _start
_start:
    {producer}
    {plain}
    {producer}
    {marked}
.globl __tls_get_addr
__tls_get_addr: blr
.long _GLOBAL_OFFSET_TABLE_
.section .tdata,"awT",@progbits
.space 16
.globl tv
.type tv,@tls_object
tv: .long 42
"#
        );
        let obj = t.obj_for("tls", "powerpc-linux-gnu", &[], &source);
        t.link_to_ok(&t.bald("ld.lld"), "out", &["-no-pie", &obj], false);
        let image = Image::read(&t.path("out"));
        let text = image.words(".text");
        assert_eq!(text[0] >> 16, opcode, "{producer}");
        assert_eq!(text[1], if opcode == 0x387e { 0x4800_000d } else { 0x7c63_1214 });
        assert_eq!(&text[2..4], &[0x3c62_0000, 0x3863_9010]);
        let offset = image.symbol("_GLOBAL_OFFSET_TABLE_").wrapping_add_signed(i64::from(text[0] as i16))
            - image.expect(".got").addr;
        let index = offset as usize / 4;
        assert_eq!(&image.words(".got")[index..index + slot.len()], slot);
    }
}
