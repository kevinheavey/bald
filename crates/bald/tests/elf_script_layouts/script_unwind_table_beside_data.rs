//! A script `.eh_frame` description that holds data commands and whose
//! patterns name files.
#![cfg(target_os = "linux")]

use bald_test_support_base::elf_core::TestDir;
use bald_test_support_base::elf_tools::readelf_stdout;
use bald_test_support_base::{bald_as, bald_bfd_executable};
use bald_test_support_drivers::{CheckedCommand, uncached};

fn source(name: &str) -> String {
    format!(".globl {name}\n{name}:\n.cfi_startproc\nnop\nret\n.cfi_endproc\n")
}

/// The table is one block. With no pattern for it beside `LONG(0)`, bald gave
/// the output only the terminator's place and wrote zeros over every record,
/// so nothing could unwind. GNU ld 2.44 and LLD 23 keep both functions' FDEs.
#[test]
fn the_unwind_table_keeps_its_place_beside_data() {
    let Some(mut t) = TestDir::x86_64_quiet() else { return };
    t.object("first.s", &source("_start"));
    t.object("second.s", &source("second"));
    for body in [
        "KEEP(*(EXCLUDE_FILE(*first.o) .eh_frame)) LONG(0)",
        "*second.o(.eh_frame) LONG(0)",
        "KEEP(*(.eh_frame)) LONG(0)",
        "LONG(0)",
    ] {
        t.write(
            "script.ld",
            format!(
                "SECTIONS {{ . = 0x10000; .text : {{ *(.text) }} .eh_frame_hdr : {{ *(.eh_frame_hdr) }}
                 .eh_frame : {{ {body} }} }}"
            ),
        );
        for linker in [bald_bfd_executable(), bald_as(t.dir.path(), "ld.lld")] {
            let image = t.path("image");
            let _ = std::fs::remove_file(&image);
            uncached(linker)
                .args(["--no-fork", "--eh-frame-hdr", "-T"])
                .arg(t.path("script.ld"))
                .arg(t.path("first.o"))
                .input_output(t.path("second.o"), &image)
                .checked_output();
            let frames = readelf_stdout(&["-wf"], &image);
            assert_eq!(frames.matches(" FDE cie=").count(), 2, "`{body}': {frames}");
            assert!(frames.contains("pc=0000000000010000.."), "`{body}': {frames}");
        }
    }
}
