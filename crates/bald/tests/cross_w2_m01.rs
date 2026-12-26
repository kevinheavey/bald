#![cfg(target_os = "linux")]

use bald_test_support_base::elf_core::output_ok;
use bald_test_support_base::elf_tools::{bald_ok, read_at_va, readelf_stdout, sym_addr, tools_available};
use std::process::Command;

/// GNU ld 2.44 preserves the RELA addends through -r but writes the slot
/// displacement alone in a final link. Find each slot by its loader record
/// so the check is independent of GOT order and header size.
#[test]
fn m68k_got_offsets_after_partial_link() {
    if !tools_available(&["m68k-linux-gnu-as", "llvm-nm", "readelf"]) {
        return;
    }
    let dir = tempfile::tempdir().unwrap();
    let assemble = |name: &str, source: &str| {
        let src = dir.path().join(name);
        let obj = src.with_extension("o");
        std::fs::write(&src, source).unwrap();
        output_ok(Command::new("m68k-linux-gnu-as").arg("-o").arg(&obj).arg(src), name);
        obj
    };
    let lib = assemble("lib.s", ".data\n.globl ext\next: .long 17\n");
    let dso = dir.path().join("lib.so");
    bald_ok(&dso, &["-shared"], &[&lib]);
    let pad = assemble("pad.s", ".text\nnop\n.data\n.long 0\n");
    let obj = assemble(
        "main.s",
        r"
.data
local: .long 42
.text
.globl _start
_start:
    lea (_GLOBAL_OFFSET_TABLE_@GOTPC,%pc),%a5
fields:
.irp name,local,ext
.irp delta,4,-32
    .reloc .,R_68K_GOT16O,\name+\delta
    .short 0
    .reloc .,R_68K_GOT32O,\name+\delta
    .long 0
.endr
.endr
",
    );
    let partial = dir.path().join("partial.o");
    bald_ok(&partial, &["-r"], &[&pad, &obj]);
    let pie = dir.path().join("pie");
    bald_ok(&pie, &["-pie"], &[&partial, &dso]);

    let got = sym_addr(&pie, "_GLOBAL_OFFSET_TABLE_");
    let fields = sym_addr(&pie, "fields");
    let relocs = readelf_stdout(&["-rW"], &pie);
    for (offset, kind) in [(0, "R_68K_RELATIVE"), (12, "R_68K_GLOB_DAT")] {
        let line = relocs.lines().find(|line| line.contains(kind)).expect(kind);
        let slot = u64::from_str_radix(line.split_whitespace().next().unwrap(), 16).unwrap();
        let displacement = i16::try_from(slot - got).unwrap();
        let short = displacement.to_be_bytes();
        let long = i32::from(displacement).to_be_bytes();
        let pair = [short.as_slice(), long.as_slice()].concat();
        assert_eq!(read_at_va(&pie, fields + offset, 12), pair.repeat(2), "{kind}");
    }
}
