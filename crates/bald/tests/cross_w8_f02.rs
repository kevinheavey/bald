#![cfg(target_os = "linux")]

use bald_test_support_base::elf_core::TestDir;
use bald_test_support_base::elf_tools::{bald_ok, clang_object, read_at_va, sym_addr};

#[test]
fn thumb_pc8_weak() {
    let t = TestDir::new();
    // Like LLD's arm-thumb-pc8-weak.s, put ADR and LDR at both alignments
    // of P. The low byte 0xff encodes -4. Also check a positive addend.
    let source = r#"
.syntax unified
.thumb
.weak target
.type target, %function
.globl _start, literal
.p2align 2
_start:
  .reloc ., R_ARM_THM_PC8, target
  .inst.n 0xa0ff
  .reloc ., R_ARM_THM_PC8, target
  .inst.n 0x48ff
  .reloc ., R_ARM_THM_PC8, target
  .inst.n 0x4901
  .reloc ., R_ARM_THM_PC8, literal
  .inst.n 0xa2ff
  .space 4
literal:
  .word 42
"#;
    for (target, big) in [("armv7-linux-gnueabi", false), ("armebv7-linux-gnueabi", true)] {
        let obj = clang_object(&t.path("pc8.s"), source, &[&format!("--target={target}")]);
        let partial = t.path("partial.o");
        bald_ok(&partial, &["-flavor", "ld.lld", "-r"], &[&obj]);
        let mut args = vec!["-flavor", "ld.lld"];
        if big {
            args.push("--be8");
        }
        for input in [&obj, &partial] {
            let image = t.path("image");
            bald_ok(&image, &args, &[input]);
            // BE8 also stores Thumb instructions little-endian. The defined
            // ADR at P = start + 6 addresses literal at Align(P, 4) + 4 + 4.
            let code = read_at_va(&image, sym_addr(&image, "_start"), 8);
            assert_eq!(code, [0, 0xa0, 0, 0x48, 0, 0x49, 1, 0xa2], "{target} {input:?}");
        }
    }
}
