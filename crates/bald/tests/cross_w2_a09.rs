//! Cortex-A53 835769 requires a real load dependency to leave a MAC in place.
use bald_test_support_base::bald_bfd_executable;
use bald_test_support_base::elf_tools::{clang_object, read_at_va, sym_addr};
use bald_test_support_drivers::CheckedCommand;
use bald_test_support_elf::aarch64::A;
use std::process::Command;

#[test]
fn prefetch_hints_and_discarded_loads_do_not_feed_a_multiply() {
    let Some(t) = A::with_tools() else { return };
    let object = clang_object(
        &t.path("deps.s"),
        r"
        .text
0:      .quad 0
        .global _start
_start:
        prfm pldl1strm, [sp]
        madd x0, x1, x2, x3
        prfum pldl2keep, [sp, #-8]
        madd x0, x1, x2, x3
        prfm pldl2strm, [sp, x5]
        madd x0, x1, x2, x3
        prfm pldl1strm, 0b
        madd x0, x1, x2, x3
        ldr xzr, [sp]
        madd x0, xzr, x2, x3
        ldp x4, xzr, [sp]
        madd x0, x1, xzr, x3
        ldp xzr, x3, [sp]
        madd x0, x1, xzr, x3
        ldr x1, 1f
        madd x0, x1, x2, x3
        ret
        .balign 8
1:      .quad 0
",
        &["-target", "aarch64-linux-gnu"],
    );
    let exe = t.path("fixed");
    Command::new(bald_bfd_executable())
        .args(["--no-fork", "-static", "--fix-cortex-a53-835769", "-o"])
        .arg(&exe)
        .arg(object)
        .checked_output();
    let start = sym_addr(&exe, "_start");
    let word = |at| u32::from_le_bytes(read_at_va(&exe, at, 4).try_into().unwrap());
    let branch = |at| {
        let b = word(at);
        assert_eq!(b >> 26, 5, "expected B at {at:#x}, got {b:#010x}");
        at.wrapping_add_signed(i64::from((b << 6) as i32 >> 4))
    };
    // Prefetch hints 1, 2 and 3 coincide with Rn, Rm and Ra respectively.
    let madd = 0x9b02_0c20;
    for (i, expected) in [madd, madd, madd, madd, 0x9b02_0fe0, 0x9b1f_0c20].into_iter().enumerate() {
        let site = start + 8 * i as u64 + 4;
        let stub = branch(site);
        assert_eq!(word(stub), expected);
        assert_eq!(branch(stub + 4), site + 4);
    }
    // The pair's second result and the forward literal load really are read.
    assert_eq!(word(start + 52), 0x9b1f_0c20);
    assert_eq!(word(start + 60), madd);
}
