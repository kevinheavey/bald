#![cfg(target_os = "linux")]
//! GNU ld names a veneer `__<target>_veneer` and LLD
//! `__AArch64AbsLongThunk_<target>` after the branch's target whatever its
//! type.
use bald_test_support_base::bald_bfd_executable;
use bald_test_support_base::elf_core::TestDir;
use bald_test_support_base::elf_tools::readelf_stdout;
use bald_test_support_drivers::CheckedCommand;
use bald_test_support_drivers::write_fixture;
use std::process::Command;

#[test]
fn veneers_to_untyped_targets_carry_their_names() {
    let Some(t) = TestDir::requiring(&["aarch64-linux-gnu-as"], "aarch64 assembler missing") else {
        return;
    };
    write_fixture(
        t.path("v.s"),
        ".text\n.globl _start\n.type _start,%function\n_start:\n  bl notype\n  bl obj\n  ret\n\
         .section .text.far,\"ax\"\n.globl notype, obj\nnotype: ret\n.type obj,%object\nobj: ret\n",
    );
    write_fixture(
        t.path("far.ld"),
        "ENTRY(_start)\nSECTIONS { . = 0x400000; .text : { *(.text) } .far 0x20400000 : { *(.text.far) } }\n",
    );
    Command::new("aarch64-linux-gnu-as").current_dir(t.dir.path()).args(["v.s", "-o", "v.o"]).checked_output();
    for (personality, names) in [
        ("ld.bfd", ["__notype_veneer", "__obj_veneer"]),
        ("ld.lld", ["__AArch64AbsLongThunk_notype", "__AArch64AbsLongThunk_obj"]),
    ] {
        let exe = t.path("out");
        Command::new(bald_bfd_executable())
            .env("BALD_CACHE", "0")
            .current_dir(t.dir.path())
            .args(["-flavor", personality, "-static", "-T", "far.ld", "v.o", "-o"])
            .arg(&exe)
            .checked_output();
        let symbols = readelf_stdout(&["-sW"], &exe);
        for name in names {
            assert!(symbols.lines().any(|line| line.ends_with(&format!(" {name}"))), "{name}:\n{symbols}");
        }
    }
}
