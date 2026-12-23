#![cfg(target_os = "linux")]
//! One object's `.bss` inputs can take more than 4 GiB together, also in a
//! link that is large enough for the parallel chunk packer.

use bald_test_support_host_tools::asm_links::AsmLinks;
use bald_test_support_host_tools::elf_image::Image;

#[test]
fn sections_of_one_object_can_pass_4_gib() {
    let Some(t) = AsmLinks::ready(&["clang", "readelf"], true) else { return };
    let large: String = (0..3).map(|i| format!(".section .bss.{i},\"aw\",@nobits\n.zero 3 << 30\n")).collect();
    let large = t.obj("large", &large);
    let filler: String = (0..8200).map(|i| format!(".section .rodata.{i},\"a\"\n.byte 0\n")).collect();
    let filler = t.obj("filler", &filler);
    for linker in t.pairs().iter().flatten() {
        for inputs in [vec!["entry.o", &large], vec!["entry.o", &large, &filler]] {
            t.link_ok(linker, &inputs);
            let bss = Image::read(&t.path("out")).expect(".bss").size;
            assert_eq!(bss, 9 << 30, "{} {inputs:?}", linker.display());
        }
    }
}
