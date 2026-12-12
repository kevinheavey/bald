#![cfg(target_os = "linux")]
//! In ld.lld mode a dot assignment before the first output section reads
//! `.` relative to that section, whose end the evaluator marks with its
//! start minus one. A sum that only lands on that value (`. = . + 7` with
//! the section at 8) is an address, not the marker.
use bald_test_support_base::bald_bfd_executable;
use bald_test_support_base::elf_core::TestDir;
use bald_test_support_base::elf_tools::sym_addr;
use bald_test_support_drivers::{CheckedCommand, uncached};

#[test]
fn a_dot_one_below_the_next_section_is_an_address() {
    let Some(mut t) = TestDir::x86_64_quiet() else { return };
    let object = t.object(
        "dot.s",
        ".text\n.globl _start\n_start: ret\n.section .rodata,\"a\"\n.p2align 3\n.globl table\ntable: .quad 1, 2, 3\n",
    );
    let driver = t.path("ld.lld");
    bald_test_support_lld::stage_elf_linker(bald_bfd_executable(), &driver).unwrap();
    for (step, table) in [(6u64, 8u64), (7, 8), (8, 8), (15, 16), (0x47, 0x48)] {
        let script = t.write("dot.ld", format!("SECTIONS {{ . = . + {step:#x}; }}"));
        let image = t.path("image");
        uncached(&driver).arg("-T").arg(&script).input_output(&object, &image).checked_output();
        assert_eq!(sym_addr(&image, "table"), table, ". = . + {step:#x}");
    }
}
