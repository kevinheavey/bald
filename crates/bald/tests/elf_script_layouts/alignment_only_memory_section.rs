//! The MEMORY region of a section that only an alignment fills.
#![cfg(target_os = "linux")]

use bald_test_support_base::bald_bfd_executable;
use bald_test_support_base::elf_core::TestDir;
use bald_test_support_base::elf_tools::sym_addr;
use bald_test_support_drivers::{CheckedCommand, uncached};

/// `.pad` needs padding at 0x1234 but none at `RAM`'s aligned origin. It took
/// each place in turn, and the link failed because no pass repeated the last.
#[test]
fn a_section_that_only_aligns_settles_in_one_memory_region() {
    let Some(mut t) = TestDir::x86_64_quiet() else { return };
    let object = t.object("o.s", ".text\n.globl _start\n_start: ret\n.data\n.long 1\n");
    t.write(
        "script.ld",
        "MEMORY { ROM (rx) : ORIGIN = 0x100000, LENGTH = 1M
         RAM (w!x) : ORIGIN = 0x300010, LENGTH = 1M }
         SECTIONS { . = . + 0x1234; .pad : { . = ALIGN(16); pad_end = .; }
         .text : { *(.text) } >ROM .data : { *(.data) } >RAM }",
    );
    let image = t.path("image");
    uncached(bald_bfd_executable())
        .args(["--no-fork", "--no-warn-rwx-segments", "-T"])
        .arg(t.path("script.ld"))
        .input_output(&object, &image)
        .checked_output();
    // GNU ld 2.44 gives the same address.
    assert_eq!(sym_addr(&image, "pad_end"), 0x300010);
}
