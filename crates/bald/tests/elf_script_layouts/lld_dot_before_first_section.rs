#![cfg(target_os = "linux")]
//! In ld.lld mode a dot assignment before the first output section reads
//! `.` relative to that section, whose end the evaluator marks with its
//! start minus one. A sum that only lands on that value (`. = . + 7` with
//! the section at 8) is an address, not the marker.
use bald_test_support_base::bald_bfd_executable;
use bald_test_support_base::elf_core::TestDir;
use bald_test_support_base::elf_tools::sym_addr;
use bald_test_support_drivers::CheckedCommand;
use bald_test_support_drivers::write_fixture;
use std::process::Command;

#[test]
fn a_dot_one_below_the_next_section_is_an_address() {
    let Some(mut t) = TestDir::x86_64_quiet() else { return };
    let object = t.obj(
        "dot.s",
        ".text\n.globl _start\n_start: ret\n.section .rodata,\"a\"\n.p2align 3\n.globl table\ntable: .quad 1, 2, 3\n",
        &[],
    );
    let driver = t.path("ld.lld");
    bald_test_support_lld::stage_elf_linker(bald_bfd_executable(), &driver).unwrap();
    for (step, table) in [(6u64, 8u64), (7, 8), (8, 8), (15, 16), (0x47, 0x48)] {
        let script = write_fixture(t.path("dot.ld"), format!("SECTIONS {{ . = . + {step:#x}; }}"));
        let image = t.path("image");
        Command::new(&driver)
            .env("BALD_CACHE", "0")
            .arg("-T")
            .arg(&script)
            .arg(&object)
            .arg("-o")
            .arg(&image)
            .checked_output();
        assert_eq!(sym_addr(&image, "table"), table, ". = . + {step:#x}");
    }
}
