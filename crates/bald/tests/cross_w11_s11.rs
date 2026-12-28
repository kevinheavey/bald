//! LLVM arm-thunk-largesection.s with named call sites.
use bald_test_support_base::elf_tools::{bald_ok, clang_object, read_at_va, sym_addr, tools_available};

#[test]
fn thumb_calls_reach_both_edges_of_a_page_aligned_output() {
    if !tools_available(&["clang", "llvm-nm", "readelf"]) {
        return;
    }
    let dir = tempfile::tempdir().unwrap();
    let image = dir.path().join("image");
    let object = clang_object(
        &dir.path().join("large.s"),
        r#"
        .syntax unified
        .thumb
        .balign 4096
        .globl _start, back, ahead
        .thumb_func
_start: bx lr
        .space 4096
        .section .text.large,"ax"
        .balign 4
        .space 0x1000000 - 16
back:   bl _start
        .space 0x1000000 - 4
ahead:  bl _start
        .space 0x1000000 - 16
"#,
        &["--target=armv7a-linux-gnueabi"],
    );
    bald_ok(&image, &["-flavor", "ld.lld", "--no-incremental"], &[&object]);
    let back = sym_addr(&image, "back");
    let ahead = sym_addr(&image, "ahead");
    // BLX -16 MiB enters the ARM instruction at +4. BL +0xfffff0
    // enters the Thumb stub. Both literals are offsets from stub + 16.
    assert_eq!(read_at_va(&image, back, 4), [0x00, 0xf4, 0x00, 0xc0]);
    assert_eq!(read_at_va(&image, ahead, 4), [0xff, 0xf3, 0xf8, 0xd7]);
    for stub in [back - 0x1000000, ahead + 4 + 0xfffff0] {
        let delta = u32::from_le_bytes(read_at_va(&image, stub + 12, 4).try_into().unwrap());
        assert_eq!((stub as u32 + 16).wrapping_add(delta), sym_addr(&image, "_start") as u32 | 1);
    }
}
