#![cfg(target_os = "linux")]

use bald_test_support_host_tools::asm_links::AsmLinks;
use bald_test_support_host_tools::elf_image::Image;

#[test]
fn ppc32_pltrel24_section_offsets() {
    let Some(t) = AsmLinks::ready(&["clang"], false) else { return };
    // LLVM MC folds local labels into section addends. A named function's
    // addend, even after -r moves its .got2, must not move the entry point.
    let obj = t.obj_for(
        "call",
        "powerpc-linux-gnu",
        &[],
        ".text\n.globl _start,fn\n_start: b .text@plt+4\nbl .text@plt+32776\nbl fn@plt+32772\nfn: blr",
    );
    for (driver, first, second) in [("ld.lld", 0x4800_0004, 0x4800_0005), ("ld.bfd", 0x4800_0000, 0x4bff_fffd)] {
        t.link_to_ok(&t.bald(driver), "out", &["-static", &obj], false);
        assert_eq!(&Image::read(&t.path("out")).words(".text")[..3], &[first, second, 0x4800_0005], "{driver}");
    }
}

#[test]
fn ppc32_pltrel24_section_offset_requires_thunk() {
    let Some(t) = AsmLinks::ready(&["clang"], false) else { return };
    let obj = t.obj_for(
        "far",
        "powerpc-linux-gnu",
        &[],
        ".section .src,\"ax\"\n.globl _start\n_start: bl .dst@plt+32772\n.section .dst,\"ax\"\nnop\nblr",
    );
    // The section itself is in range, but its second instruction is not.
    t.write(
        "far.ld",
        "PHDRS { a PT_LOAD FLAGS(5); b PT_LOAD FLAGS(5); }
         SECTIONS { .src 0x14000000 : { *(.src) } :a .dst 0x15fffffc : { *(.dst) } :b }",
    );
    t.link_to_ok(&t.bald("ld.lld"), "out", &["-T", "far.ld", &obj], false);
    let text = Image::read(&t.path("out")).words(".src");
    assert_eq!(text[0], 0x4800_0005);
    // The thunk adds the signed high and low halves to its own address + 8.
    let delta = ((text[5] as i32) << 16) + i32::from(text[6] as i16);
    assert_eq!(12 + delta, 1 << 25);
}
