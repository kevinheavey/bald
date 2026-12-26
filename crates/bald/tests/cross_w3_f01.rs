//! GOT_PCADD addends on a mergeable section symbol select bytes relative to the slot.

use bald_test_support_base::elf_tools::{available, bald_ok, read_at_va, tools_available};
use bald_test_support_elf::elf_metadata::section_address;
use bald_test_support_host_tools::skip_unless;
use std::process::Command;

#[test]
fn mergeable_got_pcadd() {
    skip_unless!(tools_available(&["llvm-mc", "readelf"]));
    let dir = tempfile::tempdir().unwrap();
    let source = dir.path().join("got.s");
    let object = dir.path().join("got.o");
    let image = dir.path().join("out");
    for (addend, operands) in [(8_i64, "$a0,$a1"), (-8, "$a1,$a0")] {
        std::fs::write(
            &source,
            format!(
                r#"
.section .rodata.cst8,"aM",@progbits,8
.quad 1,2
.text
.globl _start
_start:
.Lbase:
pcaddu12i $a1,%got_pcadd_hi20(.rodata.cst8)
addi.d $a1,$a1,%got_pcadd_lo12(.Lbase)
.Lshift:
pcaddu12i $a0,%got_pcadd_hi20(.rodata.cst8{addend:+})
addi.d $a0,$a0,%got_pcadd_lo12(.Lshift)
sub.d $a0,{operands}
ori $a7,$zero,93
syscall 0
"#
            ),
        )
        .unwrap();
        let asm = Command::new("llvm-mc")
            .args(["-triple=loongarch64", "-filetype=obj", "-o"])
            .arg(&object)
            .arg(&source)
            .output()
            .unwrap();
        skip_unless!(
            asm.status.success(),
            "skipping: needs LoongArch GOT_PCADD assembly: {}",
            String::from_utf8_lossy(&asm.stderr)
        );
        for flavor in ["ld.lld", "ld.bfd"] {
            bald_ok(&image, &["-flavor", flavor, "--no-relax"], &[&object]);
            let pc = section_address(&image, ".text");
            let text = read_at_va(&image, pc, 16);
            let word = |i: usize| i32::from_le_bytes(text[i..i + 4].try_into().unwrap());
            let slot = |i: usize| {
                let high = (word(i) << 7) & !0xfff;
                let low = (word(i + 4) << 10) >> 20;
                (pc + i as u64).wrapping_add_signed(i64::from(high) + i64::from(low))
            };
            // The unshifted slot points at the original first fragment,
            // even if the linker reordered the two constants.
            let target = u64::from_le_bytes(read_at_va(&image, slot(0), 8).try_into().unwrap());
            assert_eq!(read_at_va(&image, target, 8), 1_u64.to_le_bytes());
            assert_eq!(slot(8), slot(0).wrapping_add_signed(addend), "{flavor} {addend}");
            if available("qemu-loongarch64") {
                assert_eq!(Command::new("qemu-loongarch64").arg(&image).status().unwrap().code(), Some(8));
            }
        }
    }
}
