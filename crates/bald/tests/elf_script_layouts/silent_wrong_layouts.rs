#![cfg(target_os = "linux")]
use bald_test_support_base::bald_bfd_executable;
use bald_test_support_base::elf_core::TestDir;
use bald_test_support_base::elf_tools::readelf_stdout;
use bald_test_support_drivers::{CheckedCommand, uncached};

/// GNU ld checks every section's load address against its `AT>` region,
/// including a section whose LMA starts exactly at (or past) the region's end
/// because the region is already full.
#[test]
fn lma_starting_at_full_region_end_reports_overflow() {
    let Some(mut t) = TestDir::x86_64() else { return };
    let object = t.object("full.s", ".text\n.globl _start\n_start: .fill 0x100,1,0x90\n.data\n.fill 0x80,1,1\n");
    let script = t.write("full.ld",
        "MEMORY { FLASH (rx) : ORIGIN = 0x08000000, LENGTH = 0x100\n         RAM (rwx) : ORIGIN = 0x20000000, LENGTH = 0x1000 }\n\
         SECTIONS { .text : { *(.text) } > FLASH\n           .data : { *(.data) } > RAM AT> FLASH }\n",
    );
    let output =
        uncached(bald_bfd_executable()).arg("-T").arg(&script).input_output(&object, t.path("image")).output().unwrap();
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(
        !output.status.success(),
        "a .data load image placed past the end of FLASH must not link:\n{}",
        readelf_stdout(&["-lW"], &t.path("image"))
    );
    assert!(stderr.contains("FLASH"), "{stderr}");
}

/// An orphan `.init_array` input joins the script's `.init_array` output
/// section, as GNU ld does, even when that section holds only data
/// statements.
#[test]
fn orphan_init_array_merges_into_data_only_script_section() {
    let Some(mut t) = TestDir::x86_64() else { return };
    let object = t.object(
        "ia.s",
        ".text\n.globl _start\n_start: ret\n\
         .section .init_array,\"aw\",@init_array\n.quad 0x1111\n\
         .section .fini_array,\"aw\",@fini_array\n.quad 0x2222\n\
         .data\n.quad 4\n",
    );
    let script = t.write(
        "ia.ld",
        "SECTIONS { . = 0x1000; .text : { *(.text*) } .data : { *(.data*) }\n\
         .init_array : { QUAD(0x99) } .fini_array : { QUAD(0x98) } .bss : { *(.bss) } }\n",
    );
    let image = t.path("image");
    uncached(bald_bfd_executable())
        .arg("-T")
        .arg(&script)
        .input_output(&object, &image)
        .checked_as("link data-only .init_array");
    let sections = readelf_stdout(&["-SW"], &image);
    for (name, size) in [(".init_array", "000010"), (".fini_array", "000010")] {
        let rows: Vec<_> = sections.lines().filter(|line| line.split_whitespace().any(|word| word == name)).collect();
        assert_eq!(rows.len(), 1, "expected one {name} output section:\n{sections}");
        let fields = rows[0].split_once(']').unwrap().1;
        assert_eq!(fields.split_whitespace().nth(4), Some(size), "{name} must hold both entries:\n{sections}");
    }
    let dump = readelf_stdout(&["-x", ".init_array"], &image);
    assert!(dump.contains("99000000 00000000 11110000 00000000"), "{dump}");
}
