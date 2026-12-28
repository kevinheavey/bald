//! A local-exec low reads the ADD's result unless relaxation deleted that ADD.

use bald_test_support_base::elf_core::TestDir;
use bald_test_support_base::elf_tools::{bald_ok, clang_object, read_at_va, sym_addr, tools_available};
use bald_test_support_host_tools::{clang_targets, skip_unless};

#[test]
fn only_consumers_of_a_removed_add_switch_to_tp() {
    let target = "loongarch64-linux-gnu";
    skip_unless!(tools_available(&["clang", "readelf"]) && clang_targets(&[target]));
    let t = TestDir::new();
    let source = r#"
.section .tdata,"awT",@progbits
.globl v
.space 8
v: .space 8
.text
.globl _start, fixed, next_use, first, second
_start:
 # The unrelocated ADD stays, despite marked parts on both sides.
 .reloc .,R_LARCH_TLS_LE_HI20_R,v
 .reloc .,R_LARCH_RELAX,0
 lu12i.w $t0,0
 add.d $t0,$t0,$tp
 addi.d $t0,$t0,-64
fixed:
 .reloc .,R_LARCH_TLS_LE_LO12_R,v
 .reloc .,R_LARCH_RELAX,0
 addi.d $a0,$t0,0
 .reloc .,R_LARCH_TLS_LE_HI20_R,v
 .reloc .,R_LARCH_RELAX,0
 lu12i.w $t0,0
 .reloc .,R_LARCH_TLS_LE_ADD_R,v
 .reloc .,R_LARCH_RELAX,0
 add.d $t0,$t0,$tp
next_use:
 .reloc .,R_LARCH_TLS_LE_LO12_R,v
 .reloc .,R_LARCH_RELAX,0
 addi.d $a0,$t0,0
 .reloc .,R_LARCH_TLS_LE_HI20_R,v
 .reloc .,R_LARCH_RELAX,0
 lu12i.w $a0,0
 .reloc .,R_LARCH_TLS_LE_ADD_R,v
 .reloc .,R_LARCH_RELAX,0
 add.d $a0,$a0,$tp
first:
 .reloc .,R_LARCH_TLS_LE_LO12_R,v
 .reloc .,R_LARCH_RELAX,0
 addi.d $a1,$a0,0
 b second
.section .text.more,"ax"
second:
 .reloc .,R_LARCH_TLS_LE_LO12_R,v+4
 .reloc .,R_LARCH_RELAX,0
 addi.d $a0,$a0,0
 jr $ra
"#;
    let object = clang_object(&t.path("tls.s"), source, &["-target", target]);
    let partial = t.path("partial.o");
    bald_ok(&partial, &["-r"], &[&object]);
    for input in [&object, &partial] {
        for (mode, base) in [("--no-relax", 4), ("--emit-relocs", 4), ("--relax", 2)] {
            let image = t.path("out");
            bald_ok(&image, &[mode], &[input]);
            for (label, reg, imm, dst) in [
                ("fixed", 12, 8, 4),
                ("next_use", if base == 2 { 2 } else { 12 }, 8, 4),
                ("first", base, 8, 5),
                ("second", base, 12, 4),
            ] {
                let word = 0x02c0_0000_u32 | imm << 10 | reg << 5 | dst;
                assert_eq!(read_at_va(&image, sym_addr(&image, label), 4), word.to_le_bytes(), "{label} {mode}");
            }
        }
    }
}
