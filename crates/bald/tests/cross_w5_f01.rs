//! lu52i.d can finish an absolute address in a different register.

use bald_test_support_base::elf_tools::{bald_ok, read_at_va, tools_available};
use bald_test_support_drivers::llvm_mc_file;
use bald_test_support_elf::elf_metadata::section_address;
use bald_test_support_host_tools::skip_unless;

#[test]
fn interleaved_absolute_addresses_follow_lu52i_sources() {
    skip_unless!(tools_available(&["llvm-mc", "readelf"]));
    let dir = tempfile::tempdir().unwrap();
    let object = llvm_mc_file(
        dir.path(),
        "loongarch64",
        &[],
        "absolute",
        r#"
.globl _start
_start:
lu12i.w $a0,%abs_hi20(s)
ori $a0,$a0,%abs_lo12(s)
lu12i.w $a1,%abs_hi20(t)
ori $a1,$a1,%abs_lo12(t)
lu32i.d $a0,%abs64_lo20(s)
lu32i.d $a1,%abs64_lo20(t)
lu52i.d $a3,$a1,%abs64_hi12(t)
lu52i.d $a2,$a0,%abs64_hi12(s)
"#,
    );
    let image = dir.path().join("out");
    for flavor in ["ld.bfd", "ld.lld"] {
        bald_ok(
            &image,
            &["-flavor", flavor, "--defsym=s=0x1234567887654321", "--defsym=t=0xabcdefff12345678"],
            &[&object],
        );
        let text = read_at_va(&image, section_address(&image, ".text") + 24, 8);
        // lu52i.d encodes the high 12 bits, rj and rd in bits 21:0.
        assert_eq!(u32::from_le_bytes(text[..4].try_into().unwrap()), 0x0300_0000 | 0xabc << 10 | 5 << 5 | 7);
        assert_eq!(u32::from_le_bytes(text[4..].try_into().unwrap()), 0x0300_0000 | 0x123 << 10 | 4 << 5 | 6);
    }
}
