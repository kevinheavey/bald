//! Exercise two different AArch64 layouts. Bald puts code before the
//! constant table, while LLD gives the compiled consumer a negative ADRP.
#![cfg(all(target_os = "linux", not(kani)))]
#![forbid(unsafe_code)]

use bald_validate_aarch64::validate;
use bald_validate_elf::{ReadError, parse, parse_aarch64};
use object::elf;
use std::fs;
use std::os::unix::process::CommandExt;
use std::path::Path;
use std::process::Command;

fn run(command: &mut Command) {
    let out = command.output().unwrap();
    assert!(out.status.success(), "{command:?} {out:?}");
}

fn controls(objects: &[&[u8]], image: &[u8], bti: bool) {
    let elf = parse_aarch64(image).unwrap();
    let symbol = |name: &[u8]| elf.symbols.iter().find(|s| s.name == name).unwrap();
    let file_offset = |name: &[u8]| {
        let s = symbol(name);
        let section = elf.sections[s.section];
        (section.offset + (s.value - section.addr)) as usize
    };
    let reject = |at: usize, edit: &[u8], reason: &str| {
        let mut bad = image.to_vec();
        bad[at..at + edit.len()].copy_from_slice(edit);
        let result = validate(objects, &bad);
        assert!(matches!(&result, Err(ReadError::Malformed(msg)) if msg.contains(reason)), "{reason} {result:?}");
    };
    let wrong = symbol(b"other").value;
    reject(24, &wrong.to_le_bytes(), "entry");
    reject(file_offset(b"ptr"), &(symbol(b"table").value + 4).to_le_bytes(), "ABS64");
    reject(file_offset(b"delta"), &[8], "ordinary bytes");
    let stack = elf.segments.iter().position(|p| p.kind == elf::PT_GNU_STACK).unwrap();
    reject(elf.phoff as usize + 56 * stack + 4, &[7], "program header");

    let caller = parse_aarch64(objects[1]).unwrap();
    let at = |kind| caller.relas.iter().find(|r| r.kind == kind).unwrap().offset as usize;
    let compute = symbol(b"compute").value;
    let call = at(elf::R_AARCH64_CALL26);
    // Keep a valid BL instruction and point it at another live function.
    let other = 0x9400_0000u32 | (((wrong as i64 - (compute + call as u64) as i64) / 4) as u32 & 0x03ff_ffff);
    reject(file_offset(b"compute") + call, &other.to_le_bytes(), "branch");
    let pair = at(elf::R_AARCH64_ADD_ABS_LO12_NC);
    for (offset, mask, reason) in [
        (pair - 4, 1 << 29, "page pair"),
        (pair, 1 << 12, "page pair"),
        (pair, 1 << 5, "register"),
        (at(elf::R_AARCH64_LDST32_ABS_LO12_NC), 1 << 10, "page pair"),
        (call, 1 << 31, "branch"),
    ] {
        let off = file_offset(b"compute") + offset;
        let old = u32::from_le_bytes(image[off..off + 4].try_into().unwrap());
        reject(off, &(old ^ mask).to_le_bytes(), reason);
    }
    // Same physical page, mismatched source addends. A check that only
    // compares relocated instruction bits would miss this change.
    let high = caller.relas.iter().position(|r| r.kind == elf::R_AARCH64_ADR_PREL_PG_HI21).unwrap();
    let table = caller.sections.iter().find(|s| s.name == b".rela.text").unwrap();
    let mut broken = objects[1].to_vec();
    broken[table.offset as usize + high * 24 + 16] ^= 4;
    assert!(
        matches!(validate(&[objects[0], &broken, objects[2]], image), Err(ReadError::Unsupported(s)) if s.contains("same symbol"))
    );
    let note = elf.sections.iter().find(|s| s.name == b".note.gnu.property");
    assert_eq!(note.is_some(), bti);
    if let Some(property) = note {
        assert_eq!(property.data[24], 1);
        reject(property.offset as usize + 24, &[3], "intersection");
        let p = elf.segments.iter().position(|p| p.kind == elf::PT_GNU_PROPERTY).unwrap();
        reject(elf.phoff as usize + 56 * p + 32, &[16], "note segment");
    }
}

#[test]
#[ignore = "requires Clang AArch64, ld.lld, qemu-aarch64 and BALD_INTERNAL_TEST_GC_LINKER"]
fn freestanding_c_and_assembly() {
    let linker = fs::canonicalize(std::env::var_os("BALD_INTERNAL_TEST_GC_LINKER").unwrap()).unwrap();
    let sources = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures");
    for (protect, bti) in [(false, false), (true, false), (true, true)] {
        let temp = tempfile::tempdir().unwrap();
        let dir = temp.path();
        for src in ["start.S", "work.c", "values.c"] {
            let mut cc = Command::new("clang");
            cc.current_dir(dir).args([
                "--target=aarch64-linux-gnu",
                "-O2",
                "-ffreestanding",
                "-fno-unwind-tables",
                "-fno-asynchronous-unwind-tables",
                "-fno-pic",
                "-fno-stack-protector",
                "-c",
            ]);
            if src == "start.S" && bti {
                cc.arg("-DPROFILE_BTI");
            } else if src != "start.S" && protect {
                cc.arg("-mbranch-protection=standard");
            }
            run(cc.arg(sources.join(src)));
        }
        let names = ["start.o", "work.o", "values.o"];
        let data = names.map(|n| fs::read(dir.join(n)).unwrap());
        let objects = data.each_ref().map(Vec::as_slice);
        assert!(parse(objects[0]).is_err());
        for reference in [false, true] {
            let mut cmd = if reference { Command::new("ld.lld") } else { Command::new(&linker) };
            if !reference {
                cmd.arg0("ld.lld").args(["--no-fork", "--no-incremental"]);
            }
            run(cmd
                .current_dir(dir)
                .args(["--build-id=none", "-m", "aarch64linux", "-static", "-e", "_start", "-o", "out"])
                .args(names));
            let out = dir.join("out");
            let image = fs::read(&out).unwrap();
            let report = validate(&objects, &image).unwrap();
            assert_eq!((report.sections, report.fields, report.globals), (5, 8, 8));
            let status = Command::new("qemu-aarch64").arg(&out).status().unwrap();
            assert_eq!(status.code(), Some(42));
            controls(&objects, &image, bti);
        }
    }
}
