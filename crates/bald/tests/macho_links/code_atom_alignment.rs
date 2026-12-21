//! A function keeps its offset within its section's alignment wherever it
//! is placed, as ld64's `alignmentForAddress`: hand-written code may keep
//! aligned data at an offset from its start.

use crate::dylib_link_fixture::DylibLinks;
use bald_test_support_macho::lld_pairs::Image;

#[test]
fn stripping_a_preceding_function_keeps_in_text_data_aligned() {
    let Some(t) = DylibLinks::with_tools() else { return };
    // `_load_const` starts 3 bytes into a 16-aligned `__text`, and its
    // constant pool after it is 16-aligned for `movdqa`.
    let object = t.cc(
        "x86_64",
        ".text\n.p2align 4\n_unused:\nxorl %eax, %eax\nretq\n.globl _load_const\n_load_const:\n\
         movdqa Lmask(%rip), %xmm0\nretq\n.p2align 4\nLmask: .quad 0x1122334455667788, 0\n\
         .subsections_via_symbols\n",
    );
    for flags in [&["-exported_symbol", "_load_const"][..], &["-dead_strip", "-exported_symbol", "_load_const"]] {
        let image = Image::read(&t.link("x86_64", &[&object], flags, false, false));
        let site = image.value("_load_const");
        assert_eq!(image.bytes(site, 4), [0x66, 0x0f, 0x6f, 0x05], "{flags:?}");
        let operand = (site + 8).wrapping_add_signed(i64::from(image.u32(site + 4) as i32));
        assert_eq!(operand % 16, 0, "{flags:?}: movdqa operand at {operand:#x}");
        assert_eq!(image.u64(operand), 0x1122_3344_5566_7788, "{flags:?}");
    }
}
