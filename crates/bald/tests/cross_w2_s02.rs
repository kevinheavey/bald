#![cfg(target_os = "linux")]

use bald_test_support_base::elf_core::TestDir;
use bald_test_support_base::elf_tools::{bald_ok, clang_object, read_at_va, sym_addr};

/// A label just past the last TLS byte can equal TP. SETHI zero-extends
/// its result on V9, so decoding only the low 32 bits hides a 4 GiB error.
#[test]
fn sparc64_gd_to_le_at_tls_end() {
    let Some(t) = TestDir::requiring(&["clang", "llvm-nm", "llvm-readelf"], "SPARC64 assembly and ELF inspection")
    else {
        return;
    };
    let object = clang_object(
        &t.path("gd.s"),
        r#"
        .section .tdata,"awT",@progbits
        .balign 8
        last: .xword 42
        end_tls:
        .text
        .global _start
        _start:
        .irp x,last,end_tls
            sethi %tgd_hi22(\x), %g1
            add %g1, %tgd_lo10(\x), %g1
            call __tls_get_addr, %tgd_call(\x)
             add %l7, %g1, %o0, %tgd_add(\x)
        .endr
        "#,
        &["--target=sparc64-linux-gnu"],
    );
    for flavor in ["ld.bfd", "ld.lld"] {
        let exe = t.path(flavor);
        bald_ok(&exe, &["-flavor", flavor, "-pie"], &[&object]);
        let text = read_at_va(&exe, sym_addr(&exe, "_start"), 32);
        for (seq, expected) in text.as_chunks::<16>().0.iter().zip([-8, 0]) {
            let word = |i: usize| u32::from_be_bytes(seq[i..i + 4].try_into().unwrap());
            assert_eq!(word(0) & 0xffc0_0000, 0x0300_0000); // sethi ..., %g1
            assert_eq!(word(4) & 0xffff_e000, 0x8218_6000); // xor %g1, simm13, %g1
            let hi = i64::from((word(0) & 0x3f_ffff) << 10);
            let lo = i64::from((word(4) << 19) as i32 >> 19);
            assert_eq!(hi ^ lo, expected, "{flavor} TP offset");
            assert_eq!(word(8), 0x0100_0000); // nop
            assert_eq!(word(12), 0x9001_c001); // add %g7, %g1, %o0
        }
    }
}
