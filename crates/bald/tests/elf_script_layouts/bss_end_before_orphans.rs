#![cfg(target_os = "linux")]
//! AArch64's `__bss_end__` beside an `INSERT` script. GNU ld's default script
//! assigns it directly behind `.bss`, so the zero-filled orphans it places
//! there (`.sbss`, any other name) lie outside; without a `.bss` the symbol
//! equals `__bss_start__`.
use crate::support::nm_values;
use bald_test_support_base::bald_as;
use bald_test_support_drivers::{CheckedCommand, scratch_dir};
use std::process::Command;

#[test]
fn bss_end_leaves_out_the_orphans_behind_bss() {
    if Command::new("aarch64-linux-gnu-as").arg("--version").output().is_err() {
        eprintln!("skipping: no aarch64-linux-gnu-as");
        return;
    }
    let dir = &scratch_dir();
    for orphan in [".sbss", "mybss"] {
        for bss in [16, 0] {
            let source = format!(
                ".globl _start\n_start: .long 0\n.data\n.quad 1\n.bss\n.p2align 3\nzero: .space {bss}\n\
                 .section {orphan},\"aw\",%nobits\norphan: .space 24\n\
                 .section .extra,\"a\"\n.quad 2\n"
            );
            std::fs::write(dir.join("a.s"), source).unwrap();
            Command::new("aarch64-linux-gnu-as").current_dir(dir).args(["a.s", "-o", "a.o"]).checked_output();
            for anchor in ["AFTER .text", "BEFORE .bss"] {
                let script = format!("SECTIONS {{ .extra : {{ *(.extra) }} }} INSERT {anchor};");
                std::fs::write(dir.join("insert.ld"), script).unwrap();
                let mut link = Command::new(bald_as(dir, "ld.bfd"));
                link.current_dir(dir).env("BALD_CACHE", "0").args(["-m", "aarch64linux", "-T", "insert.ld"]);
                link.args(["-u", "__bss_start__", "-u", "__bss_end__", "a.o", "-o", "exe"]).checked_output();
                let symbols = nm_values(&dir.join("exe"));
                let value = |wanted: &str| symbols.iter().find(|(name, _)| name == wanted).unwrap().1;
                let size = value("__bss_end__") - value("__bss_start__");
                assert_eq!(size, bss, "{orphan} {anchor}");
                assert!(value("orphan") >= value("__bss_end__"), "{orphan} {anchor}");
            }
        }
    }
}
