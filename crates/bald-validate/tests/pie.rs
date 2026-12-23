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
fn relative_pointers_and_rip_displacement_at_aligned_load_boundaries() {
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
            let loads = || image.segments.iter().filter(|p| p.kind == 1);
            let alignment = loads().map(|p| p.align).max().unwrap();
            let span = loads().map(|p| p.vaddr + p.memsz).max().unwrap();
            let top = ((1u64 << 47) - 1 - span) & !(alignment - 1);
            // Cross the signed 32-bit and unsigned 32-bit boundaries, then
            // place the last load as high as possible below the canonical split.
            for bias in [
                alignment,
                0x0040_0000,
                (1 << 31) - alignment,
                1 << 31,
                (1 << 32) - alignment,
                1 << 32,
                0x7f00_0000_0000,
                top,
            ] {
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

#[test]
fn incremental_pointer_history_rejects_stale_relocation_rows() {
    let Some(linker) = std::env::var_os("BALD_INTERNAL_TEST_GC_LINKER") else {
        eprintln!("skipping: BALD_INTERNAL_TEST_GC_LINKER is not set");
        return;
    };
    let linker = fs::canonicalize(linker).unwrap();
    // Same-size executable and data contributions. Change a pointer,
    // repeat the link, then move one aligned relocation site. A second,
    // unaligned pointer exercises the RELA exception to RELR packing.
    for mode in [Mode::Rela, Mode::Relr] {
        let tmp = tempfile::tempdir().unwrap();
        let dir = tmp.path();
        let function =
            assemble(dir, OBJECTS[1], ".globl f,g\nf: ret\ng: ret\n.section .note.GNU-stack,\"\",@progbits\n");
        let mut previous = Vec::new();
        let mut entry = Vec::new();
        for (stage, (target, pair)) in [("f", "f,0"), ("g", "f,0"), ("g", "f,0"), ("g", "0,f")].into_iter().enumerate()
        {
            if stage != 2 {
                entry = assemble(
                    dir,
                    OBJECTS[0],
                    &format!(
                        r#"
.text
.globl _start
_start:
  lea table(%rip),%rax
  xor %edi,%edi
  mov $60,%eax
  syscall
.data
.balign 8
table: .quad {target},g,{pair},g
.byte 0
.quad {target}
.section .note.GNU-stack,"",@progbits
"#
                    ),
                );
            }
            let mut command = Command::new(&linker);
            command.current_dir(dir).env_remove("BALD_CACHE").args([
                "--no-fork",
                "--incremental",
                "--threads=1",
                "--stats",
                "-pie",
                "--build-id=none",
                "-e",
                "_start",
                "-o",
                "out",
            ]);
            if mode == Mode::Relr {
                command.arg("--pack-dyn-relocs=relr");
            }
            let run = command.args(OBJECTS).output().unwrap();
            assert!(run.status.success(), "{run:?}");
            let route = String::from_utf8(run.stderr).unwrap();
            if stage == 2 {
                assert!(route.contains("bald: null-link"), "{route}");
            }
            let image = fs::read(dir.join("out")).unwrap();
            let opts = Options { pie: Some(mode), reserved: true, ..Options::default() };
            let check = |bytes: &[u8]| validate(&opts, &[&entry, &function], bytes);
            let coverage = check(&image).unwrap();
            assert_eq!((coverage.fields, coverage.dynamic_fields), (6, 5));
            let out = parse_pie(&image).unwrap();
            for s in out.sections.iter().filter(|s| matches!(s.name, b".rela.dyn" | b".relr.dyn")) {
                let mut bad = image.clone();
                bad[(s.offset + s.size) as usize] = 1;
                assert!(matches!(check(&bad),Err(Error::Contradiction(s)) if s.contains("spare")));
            }
            if stage == 1 || stage == 3 && mode == Mode::Relr {
                let old = parse_pie(&previous).unwrap();
                let (name, reason) =
                    if stage == 1 { (b".rela.dyn", "unexpected RELA") } else { (b".relr.dyn", "unexpected RELR") };
                let rows = section(&out, name);
                let stale = section(&old, name);
                assert_ne!(rows.data, stale.data);
                let mut bad = image.clone();
                bad[rows.offset as usize..(rows.offset + rows.size) as usize].copy_from_slice(stale.data);
                let result = check(&bad);
                assert!(matches!(&result,Err(Error::Contradiction(msg)) if msg.contains(reason)), "{result:?}");
            }
            previous = image;
        }
    }
}
