//! i386 code16 jumps carry the section addend in the displacement itself.

use bald_test_support_gold::Fixture;
use bald_test_support_host_tools::elf_image::Image;

#[test]
fn pc16_section_addend_crosses_the_sign_bit_on_the_second_partial_link() {
    let Some(t) = Fixture::new(&["as"]) else { return };
    t.asm32("pad", ".section .dest,\"ax\"\nnop\n");
    t.asm32(
        "jump",
        ".code16\n.section .dest,\"ax\"\n.space 32768\n.Ltarget: ret\n\
         .section .probe,\"ax\"\n.byte 0xa5\n.globl _start\n_start: jmp .Ltarget\n.byte 0x5a\n",
    );
    // The two bytes from the field to the next instruction give A = 32768 - 2.
    let check = |file, displacement: u16| {
        let image = Image::read(&t.path(file));
        let [lo, hi] = displacement.to_le_bytes();
        assert_eq!(image.contents(image.expect(".probe")), [0xa5, 0xe9, lo, hi, 0x5a], "{file}");
    };
    check("jump.o", 0x7ffe);
    for flavor in ["ld.bfd", "ld.lld"] {
        let link = |args: &[&str]| {
            let out = t
                .command(env!("CARGO_BIN_EXE_bald"))
                .args(["--flavor", flavor, "-m", "elf_i386"])
                .args(args)
                .output()
                .unwrap();
            assert!(out.status.success(), "{flavor} {args:?}: {}", String::from_utf8_lossy(&out.stderr));
        };
        link(&["-r", "pad.o", "jump.o", "-o", "one.o"]);
        check("one.o", 0x7fff);
        link(&["-r", "pad.o", "one.o", "-o", "two.o"]);
        check("two.o", 0x8000);
        for inputs in [&["pad.o", "pad.o", "jump.o"][..], &["two.o"]] {
            let mut args = vec!["--section-start=.probe=0x900000", "--section-start=.dest=0x900010", "-o", "out"];
            args.extend_from_slice(inputs);
            link(&args);
            // Target at 0x908012, next instruction at 0x900004.
            check("out", 0x800e);
        }
    }
}
