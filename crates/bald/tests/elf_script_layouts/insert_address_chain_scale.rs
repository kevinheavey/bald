#![cfg(target_os = "linux")]
//! In GNU mode each description of an INSERT script worked its load address
//! out from the start of the chain of `AT(LOADADDR(previous) + SIZEOF(previous))`
//! that leads to it: 3,000 descriptions took 14 seconds and 4,000 took 30.
use bald_test_support_base::elf_core::TestDir;
use std::fmt::Write as _;
use std::time::{Duration, Instant};

#[test]
fn four_thousand_chained_insert_descriptions_link_quickly() {
    let Some(mut t) = TestDir::x86_64() else { return };
    let mut source = String::from(".globl _start\n_start: ret\n.data\n.quad last\n");
    let mut script = String::from("SECTIONS { .d0 : AT(0x1000000) { *(.d.0) }\n");
    for index in 0..4_000 {
        writeln!(source, ".section .d.{index},\"aw\"\n.quad {index}").unwrap();
    }
    for index in 1..4_000 {
        let previous = index - 1;
        writeln!(script, ".d{index} : AT(LOADADDR(.d{previous}) + SIZEOF(.d{previous})) {{ *(.d.{index}) }}").unwrap();
    }
    script.push_str("last = ABSOLUTE(LOADADDR(.d3999)); } INSERT AFTER .data;");
    source.push_str(".section .note.GNU-stack,\"\",@progbits\n");
    t.add_source("t.s", &source);
    let path = t.write("chain.ld", script);
    let start = Instant::now();
    let image = t.link_ok(&["-flavor", "ld.bfd", "-T", path.to_str().unwrap()]);
    assert!(start.elapsed() < Duration::from_secs(15), "{:?}", start.elapsed());
    let symbols = bald_test_support_base::elf_tools::readelf_stdout(&["-sW"], &image);
    let last = symbols.lines().find(|line| line.ends_with(" last")).unwrap();
    assert!(last.contains(&format!("{:016x}", 0x100_0000 + 8 * 3_999)), "{last}");
}
