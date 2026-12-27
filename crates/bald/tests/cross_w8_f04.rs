#![cfg(target_os = "linux")]

use bald_test_support_base::elf_core::TestDir;
use bald_test_support_base::elf_tools::{bald_ok, clang_object, read_at_va, readelf};

#[test]
fn weak_pfdrl() {
    let Some(t) = TestDir::requiring(&["clang", readelf()], "clang and readelf required for s390x PFDRL") else {
        return;
    };
    let obj = clang_object(
        &t.path("prefetch.s"),
        ".text\n.weak missing\n.globl _start\n_start:\n\
         pfdrl 1,missing\npfdrl 2,missing\npfdrl 1,_start\n",
        &["--target=s390x-linux-gnu", "-march=z10"],
    );
    let partial = t.path("partial.o");
    bald_ok(&partial, &["-r"], &[&obj]);
    let image = t.path("image");
    for input in [&obj, &partial] {
        bald_ok(&image, &["-static", "-Ttext=0x200000000"], &[input]);
        // Two BRCL 0,0 no-ops followed by a prefetch six halfwords back.
        assert_eq!(
            read_at_va(&image, 0x2_0000_0000, 18),
            [0xc0, 4, 0, 0, 0, 0, 0xc0, 4, 0, 0, 0, 0, 0xc6, 0x12, 0xff, 0xff, 0xff, 0xfa]
        );
    }
}
