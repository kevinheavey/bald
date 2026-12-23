//! Section garbage collection and 64-bit DWARF `.eh_frame` records.
#![cfg(target_os = "linux")]

use bald_test_support_base::bald_bfd_executable;
use bald_test_support_base::elf_core::TestDir;
use bald_test_support_base::elf_tools::readelf_stdout;
use bald_test_support_drivers::{CheckedCommand, uncached};

/// GNU ld 2.44 passes a table with 64-bit records through and keeps what a
/// live function's FDE needs. bald stopped reading at the first such record:
/// it collected the personality routine and the LSDA, and the kept CIE and
/// FDE pointed at address zero.
#[test]
fn a_live_function_keeps_what_its_64_bit_records_name() {
    let Some(mut t) = TestDir::x86_64_quiet() else { return };
    t.object(
        "o.s",
        ".section .text._start,\"ax\"\n.globl _start\n_start: nop\nret\n.Lend:\n\
         .section .text.personality,\"ax\"\n.globl personality\npersonality: ret\n\
         .section .text.unused,\"ax\"\n.globl unused\nunused: ret\n\
         .section .lsda,\"a\"\n.globl lsda\nlsda: .long 7\n\
         .section .eh_frame,\"a\",@progbits\n.balign 8\n\
         .Lcie: .long 0xffffffff\n.quad .Lcie_end-.Lcie_id\n.Lcie_id: .quad 0\n\
         .byte 1\n.asciz \"zPLR\"\n.uleb128 1\n.sleb128 -8\n.byte 16\n.uleb128 7\n\
         .byte 0x1b\n.long personality-.\n.byte 0x1b\n.byte 0x1b\n.byte 0xc,7,8,0x90,1\n.balign 8\n.Lcie_end:\n\
         .long 0xffffffff\n.quad .Lfde_end-.Lfde_id\n.Lfde_id: .quad .Lfde_id-.Lcie\n\
         .long _start-.\n.long .Lend-_start\n.uleb128 4\n.long lsda-.\n.balign 8\n.Lfde_end:\n",
    );
    let image = t.path("image");
    uncached(bald_bfd_executable())
        .args(["--no-fork", "--gc-sections"])
        .input_output(t.path("o.o"), &image)
        .checked_output();
    let symbols = readelf_stdout(&["-sW"], &image);
    assert!(symbols.contains(" personality"), "{symbols}");
    assert!(symbols.contains(" lsda"), "{symbols}");
    assert!(!symbols.contains(" unused"), "{symbols}");
}
