use bald_test_support_base::elf_tools::{available, bald_ok, clang_object, read_at_va, sym_addr, tools_available};
use bald_test_support_host_tools::clang_targets;
use std::process::Command;

// Two runs of padding disappear between the call and anchor. This brings
// them closer by 8184 bytes, moving anchor + addend *away* from the call.
const PAD: &str = "
.rept 2
.reloc ., R_LARCH_ALIGN, 4092
.fill 1023, 4, 0x03400000
.endr
";

#[test]
fn call36_across_trimmed_padding() {
    if !clang_targets(&["loongarch64-linux-gnu"]) || !tools_available(&["llvm-nm"]) {
        return;
    }
    let dir = tempfile::tempdir().unwrap();
    let path = |name| dir.path().join(name);
    let image = path("out");
    let qemu = available("qemu-loongarch64");
    for delta in [0x8000000_i64, -0x8000008, 0x7fffffc, -0x8000000] {
        // Separate loads keep the output small. The callee lies inside
        // .far even at the unrelaxed displacement.
        let (sections, offset, addend) = if delta > 0 {
            (".text : { *(.text) } :t . += 0x7ffcff0; .far : { *(.far) } :f", delta - 0x7ffd000, delta)
        } else {
            (".far : { *(.far) } :f . += 0x7ffd000; .text : { *(.text) } :t", delta + 0x8001000, delta - 4096)
        };
        let script = format!(
            "ENTRY(_start) PHDRS {{ t PT_LOAD FLAGS(5); f PT_LOAD FLAGS(5); }}
            SECTIONS {{ . = 0x10000000; {sections} }}"
        );
        std::fs::write(path("link.ld"), script).unwrap();
        for marked in [true, false] {
            let marker = if marked { ".reloc ., R_LARCH_RELAX" } else { "" };
            let call = format!(
                "_start:
                .reloc ., R_LARCH_CALL36, anchor{addend:+}
                {marker}
                pcaddu18i $ra, 0
                jirl $ra, $ra, 0
                addi.d $a7, $zero, 93
                syscall 0"
            );
            let text = if delta > 0 {
                format!(".space 4096\nanchor:\n{PAD}{call}")
            } else {
                format!("{call}\n.space 4080\n{PAD}anchor:\nnop")
            };
            let asm = format!(
                r#".text
                .p2align 12
                .globl _start, anchor, callee
                {text}
                .section .far,"ax",@progbits
                .p2align 12
                .space {offset}
                callee:
                addi.d $a0, $zero, 37
                jr $ra
                .space 16384 - {offset} - 8
            "#
            );
            let obj = clang_object(&path("call.s"), &asm, &["--target=loongarch64-linux-gnu"]);
            for flavor in ["ld.bfd", "ld.lld"] {
                bald_ok(&image, &["-flavor", flavor, "--relax", "-T", path("link.ld").to_str().unwrap()], &[&obj]);
                let pc = sym_addr(&image, "_start");
                assert_eq!(pc.wrapping_add_signed(delta), sym_addr(&image, "callee"));
                let bytes = read_at_va(&image, pc, 8);
                let high = u32::from_le_bytes(bytes[..4].try_into().unwrap());
                let low = u32::from_le_bytes(bytes[4..].try_into().unwrap());
                let signed = |v: u32, bits: u32| i64::from((v << (32 - bits)) as i32 >> (32 - bits));
                let decoded = if marked && (-(1 << 27)..1 << 27).contains(&delta) {
                    assert_eq!(high >> 26, 0x15, "expected bl");
                    let imm26 = (high & 0x3ff) << 16 | (high >> 10 & 0xffff);
                    signed(imm26, 26) * 4
                } else {
                    assert_eq!(high & 0xfe00001f, 0x1e000001, "expected pcaddu18i ra");
                    assert_eq!(low & 0xfc0003ff, 0x4c000021, "expected jirl ra, ra");
                    (signed(high >> 5, 20) << 18) + signed(low >> 10, 16) * 4
                };
                assert_eq!(decoded, delta, "{flavor}, marked={marked}");
                if qemu {
                    assert_eq!(Command::new("qemu-loongarch64").arg(&image).status().unwrap().code(), Some(37));
                }
            }
        }
    }
}
