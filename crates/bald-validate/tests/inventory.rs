#![cfg(all(target_arch = "x86_64", target_os = "linux", not(kani)))]
#![forbid(unsafe_code)]

//! Compare records in wire order, including null rows and duplicates.
//! LLVM and the compiler are used only by this differential test.

mod common;

use bald_validate::{Error, Options, validate};
use bald_validate_elf::parse;
use common::{assemble, link, run};
use serde_json::{Value, json};
use std::fs;
use std::path::Path;
use std::process::Command;

fn compare(dir: &Path, path: &str) {
    eprintln!("checking {}", dir.join(path).display());
    let output = Command::new("llvm-readobj")
        .current_dir(dir)
        .args([
            "--elf-output-style=JSON",
            "--file-header",
            "--section-headers",
            "--section-data",
            "--symbols",
            "--relocations",
            "--expand-relocs",
            "--program-headers",
            path,
        ])
        .output()
        .unwrap();
    assert!(output.status.success(), "{path} {output:?}");
    let files: Vec<Value> = serde_json::from_slice(&output.stdout).unwrap();
    let [file] = files.as_slice() else { panic!("expected exactly one LLVM record") };
    let bytes = fs::read(dir.join(path)).unwrap();
    let elf = parse(&bytes).unwrap();
    let header = &file["ElfHeader"];
    let sections = file["Sections"].as_array().unwrap();
    let segments = file["ProgramHeaders"].as_array().unwrap();
    let symbols = file["Symbols"].as_array().unwrap();
    assert_eq!(header["Entry"], elf.entry);
    assert_eq!(header["ProgramHeaderOffset"], elf.phoff);
    assert_eq!(elf.sections.len(), sections.len(), "{path} sections");
    assert_eq!(elf.segments.len(), segments.len(), "{path} segments");
    assert_eq!(elf.symbols.len(), symbols.len(), "{path} symbols");
    for (i, section) in elf.sections.iter().enumerate() {
        let s = &sections[i]["Section"];
        assert_eq!(s["Index"], i);
        assert_eq!(s["Name"]["Name"].as_str().unwrap().as_bytes(), section.name);
        assert_eq!(s["Type"]["Value"], section.kind);
        assert_eq!(s["Flags"]["Value"], section.flags);
        assert_eq!(s["Address"], section.addr);
        assert_eq!(s["Offset"], section.offset);
        assert_eq!(s["Size"], section.size);
        assert_eq!(s["AddressAlignment"], section.align);
        assert_eq!(s["EntrySize"], section.entsize);
        assert_eq!(s["Link"], section.link);
        assert_eq!(s["Info"], section.info);
        if section.kind == 8 {
            assert!(section.data.is_empty(), "SHT_NOBITS");
        } else {
            assert_eq!(s["SectionData"]["Bytes"], json!(section.data), "{path} section {i}");
        }
    }
    for (i, p) in elf.segments.iter().enumerate() {
        let h = &segments[i]["ProgramHeader"];
        assert_eq!(h["Type"]["Value"], p.kind);
        assert_eq!(h["Flags"]["Value"], p.flags);
        assert_eq!(h["Offset"], p.offset);
        assert_eq!(h["VirtualAddress"], p.vaddr);
        assert_eq!(h["FileSize"], p.filesz);
        assert_eq!(h["MemSize"], p.memsz);
        assert_eq!(h["Alignment"], p.align);
    }
    for (i, symbol) in elf.symbols.iter().enumerate() {
        let s = &symbols[i]["Symbol"];
        // LLVM displays the referenced section's name for an unnamed STT_SECTION.
        let name = if s["Name"]["Value"] == 0 { "" } else { s["Name"]["Name"].as_str().unwrap() };
        assert_eq!(name.as_bytes(), symbol.name, "{path} symbol {i}");
        assert_eq!(s["Binding"]["Value"], symbol.bind);
        assert_eq!(s["Type"]["Value"], symbol.kind);
        assert_eq!(s["Other"]["Value"], symbol.vis);
        assert_eq!(s["Section"]["Value"], symbol.section);
        assert_eq!(s["Value"], symbol.value);
        assert_eq!(s["Size"], symbol.size);
    }
    let mut fields = elf.relas.iter().enumerate();
    for block in file["Relocations"].as_array().unwrap() {
        let table = block["SectionIndex"].as_u64().unwrap() as usize;
        let section = &sections[table]["Section"]["Info"];
        for row in block["Relocs"].as_array().unwrap() {
            let r = &row["Relocation"];
            let (i, field) = fields.next().expect("missing relocation");
            // LLVM prints the two's-complement addend as a u64.
            assert_eq!(
                json!([section, r["Offset"], r["Type"]["Value"], r["Symbol"]["Value"], r["Addend"]]),
                json!([field.section, field.offset, field.kind, field.symbol, field.addend as u64]),
                "{path} relocation {i}"
            );
        }
    }
    assert_eq!(fields.count(), 0, "{path} extra relocations");
}

#[test]
#[ignore = "requires llvm-readobj, GCC and GNU binutils"]
fn inventories_match_llvm_including_relocatable_and_stripped_links() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    assemble(
        dir,
        "entry.o",
        r#"
.globl _start
.weak optional
_start:
  call compute
  mov $local,%rax
  ret
.data
.quad optional + 17
.quad compute - .
.quad local - 11
.quad compute
.local local
local: .quad 10
.globl abs
.set abs, 123
.section .note.GNU-stack,"",@progbits
"#,
    );
    fs::write(
        dir.join("provider.c"),
        r#"
__attribute__((visibility("hidden"))) int hidden;
int *ref = &hidden;
int compute(void) { return *ref + hidden; }
"#,
    )
    .unwrap();
    run(
        dir,
        Command::new("gcc").args([
            "-c",
            "-O1",
            "-fcommon",
            "-fno-pie",
            "-ffunction-sections",
            "-fdata-sections",
            "provider.c",
        ]),
    );
    let inputs = ["entry.o", "provider.o"];
    run(dir, Command::new("ld.bfd").args(["-r", "-o", "combined.o"]).args(inputs));
    run(dir, Command::new("ld.bfd").args(["-static", "--emit-relocs", "-o", "gnu"]).args(inputs));
    for path in ["entry.o", "provider.o", "combined.o", "gnu"] {
        compare(dir, path);
    }
    for stripped in [false, true] {
        link(dir, &inputs, false, stripped);
        compare(dir, "out");
    }
}

#[test]
fn hostile_lengths_indices_and_repeated_fields() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let object = assemble(dir, "in.o", ".globl _start\n_start: call _start\nret\n.data\n.quad _start, _start\n");
    let image = link(dir, &["in.o"], false, false);
    let check = |bytes: &[u8]| validate(&Options::default(), &[bytes], &image);
    assert_eq!(check(&object).unwrap().fields, 3);

    // Every proper prefix loses at least one byte of the section table.
    let elf = parse(&object).unwrap();
    let table = u64::from_le_bytes(object[40..48].try_into().unwrap()) as usize;
    assert_eq!(table + elf.sections.len() * 64, object.len());
    for end in 0..object.len() {
        assert!(parse(&object[..end]).is_err(), "accepted length {end}");
    }
    let section = |name| {
        let i = elf.sections.iter().position(|s| s.name == name).unwrap();
        (table + 64 * i, elf.sections[i].offset as usize)
    };
    let (symbols, symbol) = section(b".symtab".as_slice());
    let (text, _) = section(b".rela.text");
    let (data, field) = section(b".rela.data");
    let reject = |at, bytes: &[u8]| {
        let mut bad = object.clone();
        bad[at..at + bytes.len()].copy_from_slice(bytes);
        assert!(parse(&bad).is_err(), "accepted {bytes:?} at {at}");
    };
    // Two tables must not share a file range even if each range fits.
    reject(text + 24, &(field as u64).to_le_bytes());
    for size in [object.len() as u64, 1 << 32, 1 << 63, u64::MAX - 23, u64::MAX] {
        for at in [40, symbols + 24, symbols + 32, data + 24, data + 32, data + 56] {
            reject(at, &size.to_le_bytes());
        }
    }
    for index in [object.len() as u32, 1 << 31, u32::MAX] {
        for at in [symbols + 40, symbols + 44, symbol + 24, data + 40, data + 44, field + 12] {
            reject(at, &index.to_le_bytes());
        }
    }
    // A duplicate row is a real wire record. Preserve it in the reader,
    // but do not grant coverage for an omitted or overlapping field.
    for offset in [0u64, 1, 7, 9, 1 << 32, u64::MAX - 7, u64::MAX] {
        let mut bad = object.clone();
        bad[field + 24..field + 32].copy_from_slice(&offset.to_le_bytes());
        assert_eq!(parse(&bad).unwrap().relas.len(), 3);
        assert!(
            matches!(check(&bad), Err(Error::Unsupported(reason)) if reason.contains("overlapping or out-of-bounds"))
        );
    }
    // Flip every bit in turn. Some changes remain legal, but no record
    // count may exceed the number of complete non-overlapping rows.
    let mut bad = object.clone();
    for at in 0..bad.len() {
        for bit in 0..8 {
            bad[at] ^= 1 << bit;
            if let Ok(elf) = parse(&bad) {
                assert!(elf.symbols.len() + elf.relas.len() <= bad.len() / 24);
            }
            bad[at] ^= 1 << bit;
        }
    }
}

#[test]
#[ignore = "requires llvm-readobj and the complete library survey after strict replay"]
fn library_histories_match_llvm() {
    let root = std::env::var_os("BALD_INTERNAL_TEST_LIBRARY_SURVEY").unwrap();
    let root = fs::canonicalize(root).unwrap();
    let manifest: Value = serde_json::from_slice(&fs::read(root.join("manifest.json")).unwrap()).unwrap();
    let cases = manifest["cases"].as_object().unwrap();
    assert_eq!(cases.len(), 16);
    for case in cases.keys() {
        for name in ["entry.o", "probe.o", "out"] {
            compare(&root.join(case), name);
        }
    }

    // One unchanged archive per library. Include even the unselected objects.
    for archive in ["brotli/cold/0/libbrotlicommon.a", "zlib/cold/0/libz.a"] {
        let path = root.join(archive);
        let table = Command::new("ar").arg("t").arg(&path).output().unwrap();
        assert!(table.status.success() && !table.stdout.is_empty());
        let tmp = tempfile::tempdir().unwrap();
        let mut names = std::collections::BTreeSet::new();
        for name in std::str::from_utf8(&table.stdout).unwrap().lines() {
            assert!(names.insert(name), "ambiguous {archive} member {name}");
            let member = Command::new("ar").arg("p").arg(&path).arg(name).output().unwrap();
            assert!(member.status.success());
            eprintln!("{archive} member {name}");
            fs::write(tmp.path().join("member.o"), member.stdout).unwrap();
            compare(tmp.path(), "member.o");
        }
    }
}
