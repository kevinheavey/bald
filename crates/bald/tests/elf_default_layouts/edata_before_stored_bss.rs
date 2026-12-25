//! `_edata` lies before `.bss` even if an input has bytes for it.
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

/// The values are those of GNU ld 2.42.
#[test]
fn gnu_edata_precedes_a_bss_with_bytes() {
    for (name, parts, [data, bss, end]) in [
        ("data", &[DATA, STORED, ZEROS][..], [0x402008, 0x402008, 0x402018]),
        ("aligned", &[DATA, ALIGNED], [0x402008, 0x402040, 0x402048]),
        ("alone", &[STORED, ZEROS], [0x402000, 0x402000, 0x402010]),
        ("relro", &[ARRAY, STORED], [0x403000, 0x403000, 0x403008]),
    ] {
        let Some(mut t) = TestDir::x86_64() else { return };
        t.add_source("stored.s", &format!("{START}{}", parts.concat()));
        let output = t.path("stored");
        Command::new(bald_as(t.dir.path(), "ld.bfd"))
            .args(["-static", "-o"])
            .arg(&output)
            .args(&t.objects)
            .checked_as("link a .bss with bytes");
        let image = Image::read(&output);
        let names = image.symbols();
        assert_eq!([names["_edata"], names["__bss_start"], names["_end"]], [data, bss, end], "{name}");
    }
}
