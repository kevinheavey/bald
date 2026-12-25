//! `_edata` lies before `.bss` even if an input has bytes for it, and `__bss_start` is aligned like `.bss`, even if -Tbss
//! puts the section elsewhere.
#![cfg(all(target_os = "linux", target_arch = "x86_64"))]

use bald_test_support_base::bald_as;
use bald_test_support_base::elf_core::TestDir;
use bald_test_support_drivers::CheckedCommand;
use bald_test_support_host_tools::elf_image::Image;
use std::process::Command;

const START: &str =
    ".globl _start\n.text\n_start: ret\n.quad _end, _edata, __bss_start\n.section .note.GNU-stack,\"\",@progbits\n";
const DATA: &str = ".data\n.quad 1\n";
const ARRAY: &str = ".section .init_array,\"aw\"\n.quad 0\n";
const STORED: &str = ".section .bss.x,\"aw\",@progbits\n.quad 2\n";
const ALIGNED: &str = ".section .bss.x,\"aw\",@progbits\n.balign 64\n.quad 2\n";
const ZEROS: &str = ".section zeros,\"aw\",@nobits\n.zero 8\n";

const PLACED: &str = "-Tbss=0x500000";

/// The values are those of GNU ld 2.42, which aligns the address for `.bss` before it uses the one of -Tbss.
#[test]
fn gnu_names_around_an_unusual_bss() {
    for (name, option, parts, [data, bss, end]) in [
        ("data", "-static", &[DATA, STORED, ZEROS][..], [0x402008, 0x402008, 0x402018]),
        ("aligned", "-static", &[DATA, ALIGNED], [0x402008, 0x402040, 0x402048]),
        ("alone", "-static", &[STORED, ZEROS], [0x402000, 0x402000, 0x402010]),
        ("relro", "-static", &[ARRAY, STORED], [0x403000, 0x403000, 0x403008]),
        ("placed", PLACED, &[DATA, ".bss\n.balign 64\n.zero 8\n"], [0x402008, 0x402040, 0x500008]),
        ("placed empty", PLACED, &[DATA, ".bss\n.balign 64\n"], [0x402008, 0x402040, 0x402040]),
        ("placed stored", PLACED, &[DATA, ALIGNED], [0x402008, 0x402040, 0x500008]),
    ] {
        let Some(mut t) = TestDir::x86_64() else { return };
        t.add_source("stored.s", &format!("{START}{}", parts.concat()));
        let output = t.path("stored");
        Command::new(bald_as(t.dir.path(), "ld.bfd"))
            .args([option, "-o"])
            .arg(&output)
            .args(&t.objects)
            .checked_as("link a .bss with bytes");
        let image = Image::read(&output);
        let names = image.symbols();
        assert_eq!([names["_edata"], names["__bss_start"], names["_end"]], [data, bss, end], "{name}");
    }
}
