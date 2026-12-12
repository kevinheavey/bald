#![cfg(target_os = "linux")]
//! LLD's `--target2` default is `got-rel` whatever `-m` names; GNU ld's
//! bare-metal `armelf` emulation makes it `rel`.
use bald_test_support_base::bald_bfd_executable;
use bald_test_support_base::elf_core::TestDir;
use bald_test_support_base::elf_tools::readelf_stdout;
use bald_test_support_drivers::CheckedCommand;
use std::process::Command;

#[test]
fn lld_target2_is_got_relative_under_armelf() {
    let Some(t) = TestDir::requiring(&["clang"], "clang required") else {
        return;
    };
    std::fs::write(
        t.path("a.s"),
        ".syntax unified\n.text\n.globl _start\n_start: bx lr\n.data\n.word sym(target2)\n.data\n.globl sym\nsym: .word 1\n",
    )
    .unwrap();
    Command::new("clang")
        .current_dir(t.dir.path())
        .args(["--target=armv7a-linux-gnueabihf", "-c", "a.s", "-o", "a.o"])
        .checked_output();
    let out = t.path("out");
    Command::new(bald_bfd_executable())
        .env("BALD_CACHE", "0")
        .args(["-flavor", "ld.lld", "-m", "armelf"])
        .arg(t.path("a.o"))
        .arg("-o")
        .arg(&out)
        .checked_output();
    let sections = readelf_stdout(&["-SW"], &out);
    assert!(sections.contains(" .got "), "TARGET2 takes a GOT slot:\n{sections}");
}
