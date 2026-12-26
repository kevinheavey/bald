//! LoongArch local-exec relaxation across a partial link's input boundaries.

use bald_test_support_base::elf_core::TestDir;
use bald_test_support_base::elf_tools::{bald_ok, clang_object, read_at_va, sym_addr, tools_available};
use bald_test_support_host_tools::{clang_targets, skip_unless};

#[test]
fn adjacent_tls_sequences_cannot_authorize_deleting_a_split_add() {
    let target = "loongarch64-linux-gnu";
    skip_unless!(tools_available(&["clang", "readelf"]) && clang_targets(&[target]));
    let t = TestDir::new();
    // Model ld -r concatenating .text from two inputs. GNU as -mno-relax
    // resolved the beqz to +8 but still marked the add. Its high and low
    // parts live in other sections. The second input permits relaxation.
    let fixed = r"
.globl _start, landing
_start:
 .word 0x40000800
 .reloc .,R_LARCH_TLS_LE_ADD_R,v
 .reloc .,R_LARCH_RELAX,0
 add.d $t0,$t0,$tp
landing:
 syscall 0
";
    let movable = r"
.globl other, end_other
other:
 .reloc .,R_LARCH_TLS_LE_HI20_R,w
 .reloc .,R_LARCH_RELAX,0
 lu12i.w $t1,0
 .reloc .,R_LARCH_TLS_LE_ADD_R,w
 .reloc .,R_LARCH_RELAX,0
 add.d $t1,$t1,$tp
 .reloc .,R_LARCH_TLS_LE_LO12_R,w
 .reloc .,R_LARCH_RELAX,0
 ld.bu $a0,$t1,0
end_other:
 jr $ra
";
    for (first, second) in [(fixed, movable), (movable, fixed)] {
        let source =
            format!(".section .tdata,\"awT\",@progbits\n.globl v,w\nv: .byte 37\nw: .byte 42\n.text\n{first}{second}");
        let object = clang_object(&t.path("merged.s"), &source, &["-target", target]);
        let image = t.path("out");
        bald_ok(&image, &["--relax"], &[&object]);
        let addr = |name| sym_addr(&image, name);
        let start = addr("_start");
        assert_eq!(read_at_va(&image, start, 4), 0x4000_0800_u32.to_le_bytes());
        assert_eq!(addr("landing"), start + 8);
        assert_eq!(addr("end_other") - addr("other"), 4);
    }
}
