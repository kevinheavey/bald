#![cfg(all(target_arch = "x86_64", target_os = "linux", not(kani)))]
#![forbid(unsafe_code)]

mod common;

use bald_validate::{Error, Options, validate};
use bald_validate_elf::{Elf, Section, parse_pie};
use bald_validate_pie::Mode;
use common::{assemble, run};
use std::fs;
use std::path::Path;
use std::process::Command;

const OBJECTS: [&str; 2] = ["entry.o", "function.o"];

fn link(dir: &Path, mode: Mode, stripped: bool) -> Vec<u8> {
    let mut ld = if let Some(path) = std::env::var_os("BALD_INTERNAL_TEST_GC_LINKER") {
        let mut bald = Command::new(fs::canonicalize(path).unwrap());
        bald.args(["--no-fork", "--threads=1", "--no-incremental"]);
        if mode == Mode::Relr {
            bald.arg("--pack-dyn-relocs=relr");
        }
        bald
    } else {
        let mut bfd = Command::new("ld.bfd");
        bfd.args(["--no-dynamic-linker", "-z", "separate-code"]);
        if mode == Mode::Relr {
            bfd.args(["-z", "pack-relative-relocs"]);
        }
        bfd
    };
    if stripped {
        ld.arg("-s");
    }
    run(dir, ld.args(["--build-id=none", "-pie", "-e", "_start", "-o", "out"]).args(OBJECTS));
    fs::read(dir.join("out")).unwrap()
}

fn section<'a>(image: &Elf<'a>, name: &[u8]) -> Section<'a> {
    *image.sections.iter().find(|s| s.name == name).unwrap()
}

fn fixture(dir: &Path) -> [Vec<u8>; 2] {
    [
        assemble(
            dir,
            OBJECTS[0],
            r#"
          .text
          .globl _start
          _start: lea table(%rip), %rax
          call f
          ret
          .data
          .balign 8
          table: .quad _start,table+8,f-1
          .zero 8
          .quad table+32
          .section .note.GNU-stack,"",@progbits
        "#,
        ),
        assemble(dir, OBJECTS[1], ".globl f\nf: ret\n.section .note.GNU-stack,\"\",@progbits\n"),
    ]
}

fn u64_at(bytes: &[u8], start: usize) -> u64 {
    u64::from_le_bytes(bytes[start..start + 8].try_into().unwrap())
}

fn overwrite(bytes: &mut [u8], start: usize, value: u64) {
    bytes[start..start + 8].copy_from_slice(&value.to_le_bytes());
}

#[test]
fn relative_pointers_and_rip_displacement_at_two_load_bases() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let inputs = fixture(dir);
    let inputs = inputs.each_ref().map(Vec::as_slice);
    for mode in [Mode::Rela, Mode::Relr] {
        for stripped in [false, true] {
            let options = Options { pie: Some(mode), stripped, ..Options::default() };
            let output = link(dir, mode, stripped);
            let report = validate(&options, &inputs, &output).unwrap();
            assert_eq!((report.sections, report.fields, report.dynamic_fields), (3, 6, 4));
            let image = parse_pie(&output).unwrap();
            let data = section(&image, b".data");
            let text = section(&image, b".text");
            let disp = i32::from_le_bytes(text.data[3..7].try_into().unwrap());
            for bias in [0x0040_0000u64, 0x7f00_0000_0000] {
                for p in image.segments.iter().filter(|p| p.kind == 1) {
                    assert!(bias.is_multiple_of(p.align));
                    assert!(bias + p.vaddr + p.memsz < (1 << 47));
                }
                let start = bias + image.entry;
                let table = bias + data.addr;
                let callee = start + 13;
                let call = i32::from_le_bytes(text.data[8..12].try_into().unwrap());
                assert_eq!((start + 12).wrapping_add_signed(i64::from(call)), callee);
                assert_eq!((start + 7).wrapping_add_signed(i64::from(disp)), table);
                let mut loaded = data.data.to_vec();
                match mode {
                    Mode::Rela => {
                        for row in section(&image, b".rela.dyn").data.as_chunks::<24>().0 {
                            let offset = (bias + u64_at(row, 0) - table) as usize;
                            overwrite(&mut loaded, offset, bias.wrapping_add(u64_at(row, 16)));
                        }
                    }
                    Mode::Relr => {
                        // Independent loader probe: shift off the tag then
                        // advance the pointer one machine word per bitmap bit.
                        let mut offset = 0;
                        for row in section(&image, b".relr.dyn").data.as_chunks::<8>().0 {
                            let entry = u64_at(row, 0);
                            let (mut mask, words) = if entry & 1 == 0 {
                                offset = (bias + entry - table) as usize;
                                (1, 1)
                            } else {
                                (entry >> 1, 63)
                            };
                            for _ in 0..words {
                                if mask & 1 != 0 {
                                    let value = u64_at(&loaded, offset);
                                    overwrite(&mut loaded, offset, bias.wrapping_add(value));
                                }
                                offset += 8;
                                mask >>= 1;
                            }
                        }
                    }
                }
                let actual: Vec<_> = loaded.as_chunks::<8>().0.iter().map(|row| u64_at(row, 0)).collect();
                assert_eq!(actual, [start, table + 8, callee - 1, 0, table + 32]);
            }
        }
    }
}

#[test]
fn dynamic_coverage_is_distinct_from_correct_static_fields() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let inputs = fixture(dir);
    let inputs = inputs.each_ref().map(Vec::as_slice);
    let executable = common::link(dir, &OBJECTS, false, false);
    assert_eq!(validate(&Options::default(), &inputs, &executable).unwrap().dynamic_fields, 0);
    for mode in [Mode::Rela, Mode::Relr] {
        let options = Options { pie: Some(mode), ..Options::default() };
        let output = link(dir, mode, false);
        assert!(validate(&options, &inputs, &executable).is_err());
        assert!(validate(&Options::default(), &inputs, &output).is_err());
        let image = parse_pie(&output).unwrap();
        let data = section(&image, b".data");
        let text = section(&image, b".text");
        let mut candidate = output.clone();
        let reason = match mode {
            Mode::Rela => {
                let reloc = section(&image, b".rela.dyn").offset as usize;
                // Two writes to the same location, correct number of records.
                overwrite(&mut candidate, reloc + 24, u64_at(&output, reloc));
                "unexpected RELA"
            }
            Mode::Relr => {
                let packed = section(&image, b".relr.dyn");
                assert_eq!(packed.size, 16);
                let bitmap = packed.offset as usize + 8;
                // Clear the second pointer's bit, leaving table size intact.
                overwrite(&mut candidate, bitmap, u64_at(&output, bitmap) & !2);
                "missing dynamic relocation"
            }
        };
        let err = validate(&options, &inputs, &candidate).unwrap_err();
        assert!(matches!(&err, Error::Contradiction(s) if s.contains(reason)), "{err}");
        for offset in [data.offset, text.offset + 3, text.offset + 8] {
            let mut bad = output.clone();
            bad[offset as usize] ^= 1;
            let err = validate(&options, &inputs, &bad).unwrap_err();
            assert!(matches!(&err, Error::Contradiction(s) if s.contains("expected target")), "{err}");
        }
    }
}
