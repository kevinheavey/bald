#![cfg(target_os = "linux")]

use bald_test_support_host_tools::asm_links::AsmLinks;
use bald_test_support_host_tools::elf_image::Image;

fn link(t: &AsmLinks, body: &str) -> Vec<u32> {
    let source = format!(
        ".text\n.globl _start\n_start:\n{body}\n.globl __tls_get_addr\n__tls_get_addr: blr
         .section .tdata,\"awT\",@progbits
         .globl x,y
         x: .space 16
         y: .long 42"
    );
    let obj = t.obj_for("tls", "powerpc-linux-gnu", &[], &source);
    t.link_to_ok(&t.bald("ld.lld"), "out", &["-no-pie", &obj], false);
    Image::read(&t.path("out")).words(".text")
}

#[test]
fn ppc32_scheduled_gd() {
    let Some(t) = AsmLinks::ready(&["clang"], false) else { return };
    for gap in ["stw 0,20(1)", "lwz 8,_start@got(30)"] {
        let text = link(&t, &format!("addi 3,30,y@got@tlsgd\n{gap}\nbl __tls_get_addr(y@tlsgd)@plt"));
        assert_eq!((text[0], text[2]), (0x3c62_0000, 0x3863_9010));
    }
    // A copy of the descriptor address needs the original GOT and call.
    let text = link(&t, "addi 3,30,y@got@tlsgd\nmr 8,3\nbl __tls_get_addr(y@tlsgd)@plt");
    assert_eq!((text[0] >> 16, text[2]), (0x387e, 0x4800_0005));
}

#[test]
fn ppc32_overlapping_ie() {
    let Some(t) = AsmLinks::ready(&["clang"], false) else { return };
    for (a, b, lo3, lo8) in [("x", "x", 0x9000, 0x9000), ("y", "y", 0x9010, 0x9010), ("x", "y", 0x9000, 0x9010)] {
        for reverse in [false, true] {
            let loads = format!("lwz 3,{a}@got@tprel(30)\nlwz 8,{b}@got@tprel(30)");
            let mut adds = [format!("add 3,3,{a}@tls"), format!("add 8,8,{b}@tls")];
            let mut expected = [0x3863_0000 | lo3, 0x3908_0000 | lo8];
            if reverse {
                adds.reverse();
                expected.reverse();
            }
            let text = link(&t, &format!("{loads}\n{}", adds.join("\n")));
            assert_eq!(&text[..2], &[0x3c62_0000, 0x3d02_0000]);
            assert_eq!(&text[2..4], &expected);
        }
    }
}
