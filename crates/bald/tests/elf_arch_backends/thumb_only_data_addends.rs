#![cfg(target_os = "linux")]
//! A Thumb-only (M-profile) link keeps an odd addend on data: `buf + 1` and
//! `:lower16:(buf + 1)` name the byte after `buf`, as with GNU ld and ld.lld.
//! Only branches treat every target as Thumb there (GNU ld PR 15302).

use bald_test_support_base::bald_bfd_executable;
use bald_test_support_drivers::{CheckedCommand, command_in, uncached_in};
use std::process::Command;

#[test]
fn thumb_only_data_addends_keep_their_low_bit() {
    let dir = std::env::temp_dir().join(format!("bald-thumb-only-data-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(
        dir.join("t.s"),
        "\t.cpu cortex-m3\n\t.eabi_attribute 6, 10\n\t.eabi_attribute 7, 77\n\t.syntax unified\n\
         \t.data\n\t.globl buf\nbuf:\n\t.ascii \"abcdefg\\0\"\n\t.word buf + 1\n\t.word buf - 1\n\
         \t.text\n\t.thumb\n\t.globl f\n\t.thumb_func\nf:\n\tmovw r0, #:lower16:(buf + 1)\n\tbx lr\n",
    )
    .unwrap();
    let mut mc = Command::new("llvm-mc");
    mc.current_dir(&dir).args(["-triple=thumbv7m-linux-gnueabi", "-filetype=obj", "t.s", "-o", "t.o"]);
    assert!(mc.status().unwrap().success());
    for flavor in ["ld.bfd", "ld.lld"] {
        uncached_in(bald_bfd_executable(), &dir)
            .args(["-flavor", flavor, "-Ttext=0x10000", "-Tdata=0x20000", "-e", "f", "t.o", "-o", "out"])
            .checked_output();
        let words = |text: &str| {
            let stdout = command_in("llvm-objdump", &dir).args(["-s", "-j", ".data", "out"]).output().unwrap().stdout;
            String::from_utf8(stdout).unwrap().contains(text)
        };
        assert!(words("01000200 ffff0100"), "{flavor}");
        let text =
            String::from_utf8(command_in("llvm-objdump", &dir).args(["-d", "out"]).output().unwrap().stdout).unwrap();
        assert!(text.lines().any(|line| line.contains("movw") && line.ends_with("#0x1")), "{flavor}: {text}");
    }
}
