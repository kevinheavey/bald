#![cfg(target_os = "linux")]
//! Under a linker script whose input sections a gap separates, an erratum
//! workaround's stubs go after the input section holding the site, and the
//! veneer island at that section's end must go past them.
use bald_test_support_base::elf_core::TestDir;
use bald_test_support_base::{bald_bfd_executable, bald_executable};
use bald_test_support_drivers::CheckedCommand;
use bald_test_support_drivers::write_fixture;
use std::process::Command;

#[test]
fn erratum_stubs_and_a_veneer_island_do_not_overlap() {
    let Some(t) =
        TestDir::requiring(&["aarch64-linux-gnu-as", "qemu-aarch64-static"], "aarch64 assembler or qemu missing")
    else {
        return;
    };
    write_fixture(
        t.path("e.s"),
        ".text\n.globl _start\n.type _start,%function\n_start:\n  mov x3, #40\n  mov x4, #1\n  mov x5, #1\n  ldr x1, [sp]\n\
         \x20 madd x3, x4, x5, x3\n  bl far\n  mov x0, x3\n  mov x8, #93\n  svc #0\n\
         .section .text.far,\"ax\"\n.globl far\n.type far,%function\nfar: add x3, x3, #1\n  ret\n",
    );
    write_fixture(
        t.path("gap.ld"),
        "ENTRY(_start)\nSECTIONS {\n . = 0x400000;\n .text : {\n  *(.text)\n  . += 0x8000000;\n  *(.text.far)\n }\n}\n",
    );
    Command::new("aarch64-linux-gnu-as").current_dir(t.dir.path()).args(["e.s", "-o", "e.o"]).checked_output();
    for driver in [bald_bfd_executable(), bald_executable()] {
        let exe = t.path("out");
        Command::new(&driver)
            .env("BALD_CACHE", "0")
            .current_dir(t.dir.path())
            .args(["-static", "-T", "gap.ld", "--fix-cortex-a53-835769", "e.o", "-o"])
            .arg(&exe)
            .checked_output();
        let status = Command::new("timeout").args(["20", "qemu-aarch64-static"]).arg(&exe).status().unwrap();
        assert_eq!(status.code(), Some(42), "{}", driver.display());
        std::fs::remove_file(&exe).unwrap();
    }
}
