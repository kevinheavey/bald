#![cfg(target_os = "linux")]
//! In GNU mode ALIGNOF of an empty section that the layout has not reached evaluates its ALIGN. One that asked
//! for its own ALIGNOF, directly or through another section, overflowed the stack, a chain of sections that ask
//! twice took twice as long with each more (20 took over a second), and each query listed all addresses that
//! the script reads.
use bald_test_support_base::elf_core::TestDir;
use std::fmt::Write as _;
use std::time::{Duration, Instant};

/// The values of the symbols `names` in a link with `script`.
fn values(script: &str, names: &[&str]) -> Option<Vec<u64>> {
    let mut t = TestDir::x86_64()?;
    t.add_source("t.s", ".globl _start\n_start: ret\n.section .note.GNU-stack,\"\",@progbits\n");
    let path = t.write("t.ld", script);
    let start = Instant::now();
    let image = t.link_ok(&["-flavor", "ld.bfd", "-T", path.to_str().unwrap()]);
    assert!(start.elapsed() < Duration::from_secs(15), "{:?}", start.elapsed());
    let symbols = bald_test_support_base::elf_tools::readelf_stdout(&["-sW"], &image);
    let value = |name: &&str| {
        let line = symbols.lines().find(|line| line.split_whitespace().last() == Some(*name)).unwrap();
        u64::from_str_radix(line.split_whitespace().nth(1).unwrap(), 16).unwrap()
    };
    Some(names.iter().map(value).collect())
}

#[test]
fn a_section_that_asks_for_its_own_alignment_has_none() {
    let script = "SECTIONS { .text : { *(.text) } a = ALIGNOF(.a); b = ALIGNOF(.b); \
        .a : ALIGN(ALIGNOF(.a) + 8) { x = .; } \
        .b : ALIGN(ALIGNOF(.c)) { y = .; } .c : ALIGN(ALIGNOF(.b) + 16) { z = .; } }";
    let Some(found) = values(script, &["a", "b"]) else { return };
    assert_eq!(found, [8, 16]);
}

#[test]
fn a_chain_of_alignments_is_followed_once() {
    let mut script = String::from("SECTIONS { .text : { *(.text) } a = ALIGNOF(.a0);\n");
    for index in 0..40 {
        let next = index + 1;
        writeln!(script, ".a{index} : ALIGN(MAX(ALIGNOF(.a{next}), ALIGNOF(.a{next}))) {{ x{index} = .; }}").unwrap();
    }
    script.push_str(".a40 : ALIGN(64) { x40 = .; } }");
    let Some(found) = values(&script, &["a"]) else { return };
    assert_eq!(found, [64]);
}

#[test]
fn eight_thousand_alignments_of_later_sections_link_quickly() {
    let mut script = String::from("SECTIONS { .text : { *(.text) }\n");
    for index in 0..8_000 {
        writeln!(script, "a{index} = ALIGNOF(.a{index}) + ADDR(.a{index}) * 0;").unwrap();
    }
    for index in 0..8_000 {
        writeln!(script, ".a{index} : ALIGN(32) {{ *(.a{index}) }}").unwrap();
    }
    script.push('}');
    let Some(found) = values(&script, &["a0", "a7999"]) else { return };
    assert_eq!(found, [32, 32]);
}
