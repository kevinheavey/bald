#![cfg(target_os = "linux")]

use bald_test_support_base::elf_tools::{readelf_stdout, tools_available};
use bald_test_support_drivers::{CheckedCommand, write_fixture};
use bald_test_support_elf::elf_harness::bald_ld;
use std::process::Command;

#[test]
fn sh4_metadata_rel32_uses_the_place_only_for_live_targets() {
    if !tools_available(&["sh4-linux-gnu-as", "readelf"]) {
        return;
    }
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    let source = write_fixture(
        dir.join("refs.s"),
        r#".global _start
_start: nop
.section .gone,"ax"
dead: nop
.section .refs,""
.long _start-., _start+7-.
.section .debug_refs,""
.long 42, dead+7-., dead+7
"#,
    );
    write_fixture(dir.join("discard.ld"), "SECTIONS { .text 0x10000 : { *(.text) } /DISCARD/ : { *(.gone) } }");
    for (order, emulation, live, dead) in [
        ("--little", "shlelf_linux", "00000100 03000100", "2a000000 00000000 00000000"),
        ("--big", "shelf_linux", "00010000 00010003", "0000002a 00000000 00000000"),
    ] {
        Command::new("sh4-linux-gnu-as").arg(order).input_output(&source, dir.join("refs.o")).checked_output();
        bald_ld()
            .current_dir(dir)
            .args(["--no-fork", "-m", emulation, "-T", "discard.ld", "refs.o", "-o", "image"])
            .checked_output();
        // GNU ld clears the whole discarded field, including its in-place addend.
        for (section, expected) in [(".refs", live), (".debug_refs", dead)] {
            let dump = readelf_stdout(&["-x", section], &dir.join("image"));
            assert!(dump.contains(expected), "{emulation} {dump}");
        }
    }
}
