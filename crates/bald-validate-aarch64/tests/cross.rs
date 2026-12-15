//! Exercise two different AArch64 layouts. Bald puts code before the
//! constant table, while LLD gives the compiled consumer a negative ADRP.
#![cfg(all(target_os = "linux", not(kani)))]
#![forbid(unsafe_code)]

use bald_validate_aarch64::{validate, validate_at};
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

fn link(dir: &Path, reference: bool, names: &[&str], starts: &[(&[u8], u64)]) -> Vec<u8> {
    let linker = fs::canonicalize(std::env::var_os("BALD_INTERNAL_TEST_GC_LINKER").unwrap()).unwrap();
    let mut cmd = if reference { Command::new("ld.lld") } else { Command::new(linker) };
    if !reference {
        cmd.arg0("ld.lld").args(["--no-fork", "--no-incremental"]);
    }
    for (name, address) in starts {
        cmd.arg(format!("--section-start={}={address:#x}", std::str::from_utf8(name).unwrap()));
    }
    run(cmd
        .current_dir(dir)
        .args(["--build-id=none", "-m", "aarch64linux", "-static", "-e", "_start", "-o", "out"])
        .args(names));
    let out = dir.join("out");
    let status = Command::new("qemu-aarch64").arg(&out).status().unwrap();
    assert_eq!(status.code(), Some(42));
    fs::read(out).unwrap()
}

fn controls(objects: &[&[u8]; 3], image: &[u8], bti: bool) {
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
            let image = link(dir, reference, &names, &[]);
            let report = validate(&objects, &image).unwrap();
            assert_eq!((report.sections, report.fields, report.globals), (5, 8, 8));
            controls(&objects, &image, bti);
            if bti && !reference {
                for bytes in objects.into_iter().chain([image.as_slice()]) {
                    for end in 0..bytes.len() {
                        assert!(parse_aarch64(&bytes[..end]).is_err(), "accepted AArch64 prefix {end}");
                    }
                }
            }
        }
    }
}

#[test]
#[ignore = "requires Clang AArch64, ld.lld, qemu-aarch64 and BALD_INTERNAL_TEST_GC_LINKER"]
fn shared_range_extension_veneers_in_both_directions() {
    let sources = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures");
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    for source in ["calls.S", "far.S"] {
        run(Command::new("clang")
            .current_dir(dir)
            .args(["--target=aarch64-linux-gnu", "-c"])
            .arg(sources.join(source)));
    }
    let names = ["calls.o", "far.o"];
    let data = names.map(|n| fs::read(dir.join(n)).unwrap());
    let objects = data.each_ref().map(Vec::as_slice);
    // A read-only load separates two executable sections more than
    // 128 MiB apart, keeping the on-disk fixture below 200 KiB.
    for (text, fini) in [(0x210000, 0x1000_0000), (0x1000_0000, 0x210000)] {
        let starts = [(b".text".as_slice(), text), (b".rodata", 0x500_0000), (b".fini", fini)];
        for reference in [false, true] {
            let image = link(dir, reference, &names, &starts);
            let report = validate_at(&objects, &image, &starts).unwrap();
            assert_eq!((report.sections, report.fields, report.veneers), (3, 3, 2));
            assert!(
                matches!(validate_at(&objects, &image, &[(b".fini", text)]), Err(ReadError::Malformed(msg)) if msg.contains("expected"))
            );
            let elf = parse_aarch64(&image).unwrap();
            let symbol = |name: &[u8]| elf.symbols.iter().find(|s| s.name == name).unwrap().value;
            let file = elf.sections.iter().find(|s| s.name == b".text").unwrap().offset as usize;
            let stub = file + (symbol(b"__AArch64AbsLongThunk_far") - text) as usize;
            let wrong = symbol(b"__AArch64AbsLongThunk_alt");
            let branch = 0x9400_0000_u32 | ((wrong - (text + 8)) / 4) as u32;
            let reject = |at: usize, edit: &[u8], reason: &str| {
                let mut bad = image.clone();
                bad[at..at + edit.len()].copy_from_slice(edit);
                let result = validate_at(&objects, &bad, &starts);
                assert!(matches!(&result, Err(ReadError::Malformed(s)) if s.contains(reason)), "{result:?}");
            };
            // A legal BL to the wrong working veneer, then a legal
            // veneer to the wrong live body. Both must fail independently.
            reject(file + 8, &branch.to_le_bytes(), "expected target");
            reject(stub + 8, &symbol(b"alt").to_le_bytes(), "expected target");
            reject(stub + 4, &0xd63f_0200_u32.to_le_bytes(), "instructions"); // BLR clobbers LR
            let name = b"__AArch64AbsLongThunk_far";
            let marker = image.windows(name.len()).position(|s| s == name).unwrap();
            reject(marker, b"X", "symbol");

            // Swap both thunk destinations and the synthetic symbols
            // attesting to them. The call sites still disagree with the
            // input. Repair all three BLs to obtain a second valid island.
            let table = elf.sections.iter().find(|s| s.name == b".symtab").unwrap().offset as usize;
            let position = |name: &[u8]| table + 24 * elf.symbols.iter().position(|s| s.name == name).unwrap() + 8;
            let alt = file + (wrong - text) as usize;
            let far = symbol(name);
            let mut swapped = image.clone();
            for (at, value) in [
                (position(name), wrong),
                (position(b"__AArch64AbsLongThunk_alt"), far),
                (stub + 8, symbol(b"alt")),
                (alt + 8, symbol(b"far")),
            ] {
                swapped[at..at + 8].copy_from_slice(&value.to_le_bytes());
            }
            for (off, to) in [(0, far), (4, far), (8, wrong)] {
                let result = validate_at(&objects, &swapped, &starts);
                assert!(matches!(&result, Err(ReadError::Malformed(s)) if s.contains("expected target")), "{result:?}");
                let call = 0x9400_0000 | u32::try_from((to - text - off as u64) / 4).unwrap();
                swapped[file + off..file + off + 4].copy_from_slice(&call.to_le_bytes());
            }
            assert_eq!(validate_at(&objects, &swapped, &starts).unwrap().veneers, 2);
            let path = dir.join("out");
            fs::write(&path, swapped).unwrap();
            assert_eq!(Command::new("qemu-aarch64").arg(path).status().unwrap().code(), Some(42));

            if !reference {
                reject(file + 20, &[1], "unexplained veneer bytes");
            }
        }
    }
}

#[test]
#[ignore = "requires Clang AArch64, ld.lld, qemu-aarch64 and BALD_INTERNAL_TEST_GC_LINKER"]
fn adr_relaxation_in_both_directions() {
    use bald_validate_aarch64::validate_unrelaxed;
    let sources = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures");
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    run(Command::new("clang")
        .current_dir(dir)
        .args([
            "--target=aarch64-linux-gnu",
            "-O2",
            "-ffreestanding",
            "-fno-unwind-tables",
            "-fno-asynchronous-unwind-tables",
            "-fno-pic",
            "-fno-stack-protector",
            "-c",
        ])
        .args(["start.S", "address.c", "values.c"].map(|s| sources.join(s))));
    let names = ["start.o", "address.o", "values.o"];
    let data = names.map(|n| fs::read(dir.join(n)).unwrap());
    let objects = data.each_ref().map(Vec::as_slice);
    let obj = parse_aarch64(objects[1]).unwrap();
    let add = obj.relas.iter().find(|r| r.kind == elf::R_AARCH64_ADD_ABS_LO12_NC).unwrap();
    for reference in [false, true] {
        let unrelaxed = link(dir, reference, &["--no-relax", "start.o", "address.o", "values.o"], &[]);
        assert_eq!(validate_unrelaxed(&objects, &unrelaxed).unwrap().relaxations, 0);
        let image = link(dir, reference, &names, &[]);
        assert_eq!(validate(&objects, &image).unwrap().relaxations, 1);
        assert!(
            matches!(validate_unrelaxed(&objects, &image), Err(ReadError::Malformed(msg)) if msg.contains("--no-relax"))
        );
        let elf = parse_aarch64(&image).unwrap();
        let symbol = |name: &[u8]| elf.symbols.iter().find(|s| s.name == name).unwrap();
        let compute = symbol(b"compute");
        let text = elf.sections[compute.section];
        let place = compute.value + add.offset;
        let at = (text.offset + place - text.addr) as usize;
        let word = u32::from_le_bytes(image[at..at + 4].try_into().unwrap());
        // Retarget a well-formed ADR to a different live data object.
        let delta = symbol(b"delta").value as i64 - place as i64;
        assert!((-(1 << 20)..1 << 20).contains(&delta));
        let other = 0x1000_0000 | ((delta as u32 & 3) << 29) | ((delta as u32 & 0x1f_fffc) << 3) | (word & 31);
        for (off, value) in [(at, other), (at, word ^ 1), (at - 4, 0xd503_203f)] {
            let mut bad = image.clone();
            bad[off..off + 4].copy_from_slice(&value.to_le_bytes());
            assert!(
                matches!(validate(&objects, &bad), Err(ReadError::Malformed(s)) if s.contains("ADR relaxation") || s.contains("page pair"))
            );
        }
        let mut bad = objects[1].to_vec();
        bad[(obj.sections[add.section].offset + add.offset) as usize] ^= 1;
        assert!(
            matches!(validate(&[objects[0], &bad, objects[2]], &image), Err(ReadError::Malformed(s)) if s.contains("ADR relaxation"))
        );
    }
}

#[test]
#[ignore = "requires Clang AArch64, ld.lld, qemu-aarch64 and BALD_INTERNAL_TEST_GC_LINKER"]
fn pic_got_slots_and_relaxations() {
    let sources = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures");
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    let flags = [
        "--target=aarch64-linux-gnu",
        "-O2",
        "-ffreestanding",
        "-fno-unwind-tables",
        "-fno-asynchronous-unwind-tables",
        "-fno-stack-protector",
        "-c",
    ];
    run(Command::new("clang")
        .current_dir(dir)
        .args(flags)
        .arg("-fno-pic")
        .args(["start.S", "values.c"].map(|s| sources.join(s))));
    let names = ["start.o", "got.o", "values.o"];
    for single in [false, true] {
        let mut cc = Command::new("clang");
        cc.current_dir(dir).args(flags).arg("-fPIC");
        if single {
            cc.arg("-DONE_SLOT");
        }
        run(cc.arg(sources.join("got.c")));
        let data = names.map(|n| fs::read(dir.join(n)).unwrap());
        let objects = data.each_ref().map(Vec::as_slice);
        for reference in [false, true] {
            let args = ["--no-relax", "start.o", "got.o", "values.o"];
            let plain = link(dir, reference, &args, &[]);
            let report = bald_validate_aarch64::validate_unrelaxed(&objects, &plain).unwrap();
            assert_eq!(report.got_slots, if single { 1 } else { 2 });
            let elf = parse_aarch64(&plain).unwrap();
            let got = elf.sections.iter().find(|s| s.name == b".got").unwrap();
            let offset = got.offset as usize;
            let deny = |at: usize, edit: &[u8], reason: &str| {
                let mut bad = plain.clone();
                bad[at..at + edit.len()].copy_from_slice(edit);
                let result = validate(&objects, &bad);
                assert!(matches!(&result, Err(ReadError::Malformed(s)) if s.contains(reason)), "{result:?}");
            };
            let relro = elf.segments.iter().position(|p| p.kind == elf::PT_GNU_RELRO).unwrap();
            let length = elf.segments[relro].memsz;
            deny(elf.phoff as usize + relro * 56 + 40, &(length - 1).to_le_bytes(), "PT_GNU_RELRO");
            if !reference {
                deny(offset + got.size as usize, &[1], "GOT padding");
            }
            if !single {
                // Both entries remain valid addresses. The unchanged
                // instructions must still select the two original targets.
                let swapped = [&got.data[8..], &got.data[..8]].concat();
                deny(offset, &swapped, "GOT instruction");
                deny(offset + 8, &got.data[..8], "duplicate GOT");
                continue;
            }
            deny(offset, &[0; 8], "missing GOT pointer");
            // Near data admits ADR. Distant data requires ADRP + ADD.
            for far in [false, true] {
                let starts: &[(&[u8], u64)] = if far { &[(b".text", 0x210000), (b".data", 0x600000)] } else { &[] };
                let image = link(dir, reference, &names, starts);
                let report = validate_at(&objects, &image, starts).unwrap();
                assert_eq!((report.relaxations, report.got_slots), (1, usize::from(reference)));
                let out = parse_aarch64(&image).unwrap();
                let compute = out.symbols.iter().find(|s| s.name == b"compute").unwrap();
                let text = out.sections[compute.section];
                let first = (text.offset + compute.value - text.addr) as usize;
                let opcode = u32::from_le_bytes(image[first..first + 4].try_into().unwrap());
                assert_eq!(opcode == 0xd503_201f, !far);
                let mut bad = image.clone();
                bad[first + 4] ^= 1;
                let result = validate_at(&objects, &bad, starts);
                assert!(
                    matches!(&result, Err(ReadError::Malformed(s)) if s.contains("register") || s.contains("ADR relaxation")),
                    "{result:?}"
                );
                if reference {
                    let slot = out.sections.iter().find(|s| s.name == b".got").unwrap();
                    let mut bad = image.clone();
                    bad[slot.offset as usize] ^= 8;
                    assert!(
                        matches!(validate_at(&objects, &bad, starts), Err(ReadError::Malformed(s)) if s.contains("missing GOT pointer"))
                    );
                }
            }
        }
    }
}
