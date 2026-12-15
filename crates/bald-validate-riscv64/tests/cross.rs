//! Compare real RV64IM and RV64IMC placements with different PC-relative signs.
#![cfg(all(target_os = "linux", not(kani)))]
#![forbid(unsafe_code)]

use bald_validate_elf::{ReadError, parse, parse_riscv64};
use bald_validate_riscv64::{validate, validate_reserved};
use object::elf;
use std::fs;
use std::os::unix::process::CommandExt;
use std::path::Path;
use std::process::Command;

fn run(command: &mut Command) {
    let output = command.output().unwrap();
    assert!(output.status.success(), "{command:?} {output:?}");
}

fn controls(inputs: &[&[u8]; 3], image: &[u8], no_relax: bool, compressed: bool) {
    let elf = parse_riscv64(image).unwrap();
    let symbol = |name: &[u8]| elf.symbols.iter().find(|s| s.name == name).unwrap();
    let offset = |name: &[u8]| {
        let s = symbol(name);
        let section = elf.sections[s.section];
        (section.offset + s.value - section.addr) as usize
    };
    let reject = |at: usize, edit: &[u8], reason: &str| {
        let mut bad = image.to_vec();
        bad[at..at + edit.len()].copy_from_slice(edit);
        let result = validate(inputs, &bad, no_relax);
        assert!(matches!(&result, Err(ReadError::Malformed(msg)) if msg.contains(reason)), "{reason} {result:?}");
    };
    let other = symbol(b"other").value;
    reject(24, &other.to_le_bytes(), "entry");
    reject(offset(b"ptr"), &(symbol(b"table").value + 4).to_le_bytes(), "expected target");
    reject(offset(b"delta"), &[19], "ordinary bytes");
    let attributes = elf.sections.iter().find(|s| s.name == b".riscv.attributes").unwrap();
    reject(attributes.offset as usize + 17, &[8], "stack");
    let header = |kind| elf.phoff as usize + 56 * elf.segments.iter().position(|p| p.kind == kind).unwrap();
    reject(header(elf::PT_RISCV_ATTRIBUTES) + 4, &[6], "PT_RISCV_ATTRIBUTES");
    reject(header(elf::PT_GNU_STACK) + 4, &[7], "program header");
    let size = elf.sections.iter().find(|s| s.name == b".symtab").unwrap().offset as usize
        + 24 * elf.symbols.iter().position(|s| s.name == b"compute").unwrap()
        + 16;
    reject(size, &(symbol(b"compute").size + 4).to_le_bytes(), "resized range");

    // Change the real call to calc to point at another live function.
    let caller = parse_riscv64(inputs[1]).unwrap();
    let site = |kind| caller.relas.iter().find(|r| r.kind == kind).unwrap().offset as usize;
    let call = site(elf::R_RISCV_CALL_PLT);
    let at = offset(b"compute") + call;
    let pc = symbol(b"compute").value + call as u64;
    let delta = u32::try_from(other - pc).unwrap();
    assert!(delta < 1024 && delta.is_multiple_of(2));
    let word = |i: usize| u32::from_le_bytes(image[i..i + 4].try_into().unwrap());
    if no_relax {
        let bad = (delta << 20) | (word(at + 4) & 0xfffff);
        reject(at + 4, &bad.to_le_bytes(), "expected target");
    } else {
        let bad = (delta << 20) | 0xef;
        reject(at, &bad.to_le_bytes(), "expected target");
        reject(at, &(word(at) ^ 0x80).to_le_bytes(), "link register");
        reject(offset(b"_start") + symbol(b"_start").size as usize, &0x0010_0013_u32.to_le_bytes(), "alignment");
        assert!(matches!(validate(inputs,image,true),Err(ReadError::Malformed(msg)) if msg.contains("unpermitted")));
    }
    // Give the wrong live body the expected symbol name too. Both
    // calls (JAL and AUIPC/JALR) now agree with the output symbol table.
    // Reordering complete rows, on the other hand, is immaterial.
    let table = elf.sections.iter().find(|s| s.name == b".symtab").unwrap().offset as usize;
    let row = |name: &[u8]| table + 24 * elf.symbols.iter().position(|s| s.name == name).unwrap();
    let calc = row(b"calc");
    let other_row = row(b"other");
    let mut swapped = image.to_vec();
    swapped[calc..calc + 24].copy_from_slice(&image[other_row..other_row + 24]);
    swapped[other_row..other_row + 24].copy_from_slice(&image[calc..calc + 24]);
    validate(inputs, &swapped, no_relax).unwrap();
    for i in [calc, other_row] {
        swapped[i..i + 4].copy_from_slice(&image[i..i + 4]);
    }
    let (field, opcode) = if no_relax { (at + 4, word(at + 4) & 0xfffff) } else { (at, 0xef) };
    swapped[field..field + 4].copy_from_slice(&((delta << 20) | opcode).to_le_bytes());
    let result = validate(inputs, &swapped, no_relax);
    assert!(matches!(&result, Err(ReadError::Malformed(s)) if s.contains("wrong RV64 symbol")), "{result:?}");
    if compressed {
        let start = offset(b"_start");
        reject(48, &[0], "RVC flag");
        reject(start + 2, &[image[start + 2] ^ 0x80], "compressed branch or register");
        let stale: u16 = if no_relax { 0xe501 } else { 0xe511 };
        reject(start + 2, &stale.to_le_bytes(), "local branch target");
        reject(start + if no_relax { 12 } else { 8 }, &0xa009u16.to_le_bytes(), "local branch target");
        if !no_relax {
            reject(offset(b"choose") + 8, &0xa011u16.to_le_bytes(), "expected target");
            reject(start + 4, &0xa001u16.to_le_bytes(), "link register");
        }
    }
    let base = offset(b"compute");
    let store = base + site(elf::R_RISCV_PCREL_LO12_S) - if no_relax { 0 } else { 4 };
    for (where_, mask) in [
        (base + site(elf::R_RISCV_PCREL_HI20), 1 << 12),
        (base + site(elf::R_RISCV_PCREL_LO12_I), 1 << 20),
        (store, 1 << 7),
    ] {
        reject(where_, &(word(where_) ^ mask).to_le_bytes(), "expected target");
    }
    reject(store, &(word(store) ^ (1 << 15)).to_le_bytes(), "LO12 instruction");

    // Redirect the store relocation to a real but unrelated high anchor.
    let table = caller.sections.iter().find(|s| s.name == b".rela.text").unwrap();
    let row = caller.relas.iter().position(|r| r.kind == elf::R_RISCV_PCREL_LO12_S).unwrap();
    let wrong = caller.relas.iter().find(|r| r.kind == elf::R_RISCV_PCREL_LO12_I).unwrap().symbol as u32;
    let mut broken = inputs[1].to_vec();
    let pos = table.offset as usize + row * 24 + 12;
    broken[pos..pos + 4].copy_from_slice(&wrong.to_le_bytes());
    assert!(
        matches!(validate(&[inputs[0],&broken,inputs[2]],image,no_relax),Err(ReadError::Unsupported(s)) if s.contains("LO12 base"))
    );
}

#[test]
#[ignore = "requires Clang RV64, ld.lld, qemu-riscv64 and BALD_INTERNAL_TEST_GC_LINKER"]
fn freestanding_calls_pairs_stores_and_alignment() {
    exercise(false, false);
    exercise(true, false);
    exercise(false, true);
}

fn exercise(compressed: bool, branch: bool) {
    let linker = fs::canonicalize(std::env::var_os("BALD_INTERNAL_TEST_GC_LINKER").unwrap()).unwrap();
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    for name in ["start.S", "work.c", "values.c"] {
        let source = if branch && name == "start.S" { "branch.S" } else { name };
        fs::copy(fixtures().join(source), dir.join(name)).unwrap();
    }
    compile(dir, compressed);
    let names = ["start.o", "work.o", "values.o"];
    let data = names.map(|name| fs::read(dir.join(name)).unwrap());
    let objects = data.each_ref().map(Vec::as_slice);
    assert!(parse(objects[0]).is_err());
    for reference in [false, true] {
        for no_relax in [false, true] {
            let mut cmd = if reference { Command::new("ld.lld") } else { Command::new(&linker) };
            if !reference {
                cmd.arg0("ld.lld").args(["--no-fork", "--no-incremental"]);
            }
            run(cmd
                .current_dir(dir)
                .args(["--build-id=none", "-m", "elf64lriscv", "-static", "-e", "_start", "-o", "out"])
                .arg(if no_relax { "--no-relax" } else { "--relax" })
                .args(names));
            let out = dir.join("out");
            let image = fs::read(&out).unwrap();
            let report = validate(&objects, &image, no_relax).unwrap();
            assert_eq!(Command::new("qemu-riscv64").arg(&out).status().unwrap().code(), Some(42));
            if branch {
                assert_eq!((report.sections, report.fields, report.alignments), (5, 12, 0));
                assert_eq!((report.calls_shortened, report.removed_bytes), if no_relax { (0, 0) } else { (2, 8) });
                branch_controls(&objects, &image, no_relax);
                continue;
            }
            assert_eq!((report.sections, report.fields, report.alignments), (5, if compressed { 12 } else { 10 }, 1));
            assert_eq!(
                (report.calls_shortened, report.removed_bytes),
                match (compressed, no_relax) {
                    (false, true) => (0, 12),
                    (false, false) => (3, 20),
                    (true, true) => (0, 6),
                    (true, false) => (3, 16),
                }
            );
            controls(&objects, &image, no_relax, compressed);
            if compressed && !reference && !no_relax {
                for bytes in objects.into_iter().chain([image.as_slice()]) {
                    for end in 0..bytes.len() {
                        assert!(parse_riscv64(&bytes[..end]).is_err(), "accepted RV64 prefix {end}");
                    }
                }
            }
        }
    }
}

fn fixtures() -> std::path::PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures")
}

fn compile(dir: &Path, compressed: bool) {
    run(Command::new("clang")
        .current_dir(dir)
        .args([
            "--target=riscv64-linux-gnu",
            if compressed { "-march=rv64imc" } else { "-march=rv64im" },
            "-mabi=lp64",
            "-msmall-data-limit=0",
            "-mcmodel=medany",
            "-O2",
            "-ffreestanding",
            "-fno-unwind-tables",
            "-fno-asynchronous-unwind-tables",
            "-fno-pic",
            "-fno-stack-protector",
            "-c",
        ])
        .args(["start.S", "work.c", "values.c"]));
}

#[test]
#[ignore = "requires executable tmpfs, Clang RV64, qemu-riscv64 and BALD_INTERNAL_TEST_GC_LINKER"]
fn patch_after_relaxation_and_retarget() {
    incremental(false, true);
    incremental(true, false);
}

fn incremental(compressed: bool, no_relax: bool) {
    let linker = fs::canonicalize(std::env::var_os("BALD_INTERNAL_TEST_GC_LINKER").unwrap()).unwrap();
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    let work = fs::read_to_string(fixtures().join("work.c")).unwrap();
    let values = fs::read_to_string(fixtures().join("values.c")).unwrap();
    fs::copy(fixtures().join("start.S"), dir.join("start.S")).unwrap();
    let args = ["start.o", "work.o", "values.o"];
    let mut previous = Vec::new();
    for (delta, name, status, route) in [
        (16, "calc", 42, "startup"),
        (19, "calc", 45, "patch-link"),
        (19, "calc", 45, "null-link"),
        (19, "other", 46, "startup"),
        (17, "other", 44, "patch-link"),
        (17, "calc", 43, "startup"),
    ] {
        fs::write(dir.join("work.c"), work.replace("calc", name)).unwrap();
        fs::write(dir.join("values.c"), values.replace("delta = 16", &format!("delta = {delta}"))).unwrap();
        compile(dir, compressed);
        let data = args.map(|name| fs::read(dir.join(name)).unwrap());
        let objects = data.each_ref().map(Vec::as_slice);
        let result = Command::new(&linker)
            .arg0("ld.lld")
            .current_dir(dir)
            .env("BALD_CACHE", dir.join("cache"))
            .env("BALD_INTERNAL_REPLACE_SPACING", "0")
            .args([
                "--no-fork",
                "--incremental",
                "--stats",
                "--threads=1",
                "--build-id=none",
                "-m",
                "elf64lriscv",
                "-static",
                "-e",
                "_start",
                "-o",
                "out",
            ])
            .arg(if no_relax { "--no-relax" } else { "--relax" })
            .args(args)
            .output()
            .unwrap();
        assert!(result.status.success(), "{result:?}");
        let stderr = String::from_utf8_lossy(&result.stderr);
        let routes: Vec<_> = stderr
            .lines()
            .filter_map(|s| s.strip_prefix("bald:")?.trim().split_once(':').map(|x| x.0))
            .filter(|s| matches!(*s, "startup" | "null-link" | "patch-link" | "replace-link"))
            .collect();
        assert_eq!(routes, [route], "{stderr}");
        let out = dir.join("out");
        let image = fs::read(&out).unwrap();
        let report = validate_reserved(&objects, &image, no_relax).unwrap();
        assert_eq!(report.calls_shortened, if no_relax { 0 } else { 3 });
        assert_eq!(Command::new("qemu-riscv64").arg(&out).status().unwrap().code(), Some(status));
        if previous.is_empty() {
            assert!(validate(&objects, &image, no_relax).is_err());
            let elf = parse_riscv64(&image).unwrap();
            let text = elf.sections.iter().find(|s| s.name == b".text").unwrap();
            let start = elf.symbols.iter().find(|s| s.name == b"choose").unwrap();
            for (at, reason) in [
                ((text.offset + start.value - text.addr + start.size) as usize, "text reservation"),
                ((text.offset + text.size - 1) as usize, "text reservation"),
                (elf.phoff as usize + 56 * (elf.segments.len() - 1) + 24, "reserved program headers"),
            ] {
                let mut bad = image.clone();
                bad[at] ^= 1;
                assert!(
                    matches!(validate_reserved(&objects,&bad,no_relax),Err(ReadError::Malformed(msg))if msg.contains(reason))
                );
            }
        } else if route == "null-link" {
            assert_eq!(previous, image);
        } else {
            let why = if route == "patch-link" { "ordinary bytes" } else { "expected target" };
            let stale = validate_reserved(&objects, &previous, no_relax);
            assert!(matches!(&stale,Err(ReadError::Malformed(msg))if msg.contains(why)), "{why} {stale:?}");
        }
        previous = image;
    }
}

fn branch_controls(objects: &[&[u8]], image: &[u8], no_relax: bool) {
    let elf = parse_riscv64(image).unwrap();
    let text = elf.sections.iter().find(|s| s.name == b".text").unwrap().offset as usize;
    let back = if no_relax { 12 } else { 8 };
    for (offset, mask, reason) in [
        (0, 1 << 9, "local branch target"),
        (0, 1 << 15, "conditional branch or register"),
        (back, 1 << 9, "local branch target"),
        (back + 4, 1 << 9, "expected target"),
        (back + 8, 1 << 22, "local branch target"),
    ] {
        let mut bad = image.to_vec();
        let data = &mut bad[text + offset..text + offset + 4];
        let word = u32::from_le_bytes((&*data).try_into().unwrap()) ^ mask;
        data.copy_from_slice(&word.to_le_bytes());
        let result = validate(objects, &bad, no_relax);
        assert!(matches!(&result,Err(ReadError::Malformed(msg))if msg.contains(reason)), "{reason} {result:?}");
    }
}
