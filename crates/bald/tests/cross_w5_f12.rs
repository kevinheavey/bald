//! A deleted local-exec producer can map exactly to the end of its output slice.

use bald_test_support_base::elf_core::TestDir;
use bald_test_support_base::elf_tools::{bald_ok, clang_object, read_at_va, sym_addr, tools_available};
use bald_test_support_host_tools::{clang_targets, skip_unless};

#[test]
fn split_tls_producers_at_section_end() {
    let target = "loongarch64-linux-gnu";
    skip_unless!(tools_available(&["clang", "readelf"]) && clang_targets(&[target]));
    let t = TestDir::new();
    let next = ".section .text.next,\"ax\",@progbits";
    for (after_high, after_add) in [(next, ""), ("", next)] {
        let source = format!(
            r#"
.section .tdata,"awT",@progbits
.globl v
.byte 0
v: .byte 37
.text
.globl _start, finish
_start:
 .reloc .,R_LARCH_TLS_LE_HI20_R,v
 .reloc .,R_LARCH_RELAX,0
 lu12i.w $t0,0
{after_high}
 .reloc .,R_LARCH_TLS_LE_ADD_R,v
 .reloc .,R_LARCH_RELAX,0
 add.d $t0,$t0,$tp
{after_add}
 .reloc .,R_LARCH_TLS_LE_LO12_R,v
 .reloc .,R_LARCH_RELAX,0
 ld.bu $a0,$t0,0
 ori $a7,$zero,93
finish:
 syscall 0
"#
        );
        let object = clang_object(&t.path("split.s"), &source, &["-target", target]);
        let image = t.path("out");
        for (flag, size) in [("--no-relax", 16), ("--emit-relocs", 16), ("--relax", 8)] {
            bald_ok(&image, &[flag], &[&object]);
            let start = sym_addr(&image, "_start");
            assert_eq!(sym_addr(&image, "finish") - start, size);
            if size == 8 {
                // ld.bu $a0,$tp,1 followed by ori $a7,$zero,93.
                assert_eq!(read_at_va(&image, start, 8), [0x44, 4, 0, 0x2a, 0x0b, 0x74, 0x81, 3]);
            }
        }
    }
}
