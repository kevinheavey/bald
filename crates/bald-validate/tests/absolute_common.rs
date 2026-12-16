#![cfg(all(target_arch = "x86_64", target_os = "linux", not(kani)))]
#![forbid(unsafe_code)]
mod common;

use bald_validate::{Error, Options, validate};
use bald_validate_elf::{Elf, parse};
use common::{assemble, link, run};
use std::fs;
use std::process::Command;

const ENTRY: &str = ".text\n.globl _start\n_start: movabs $x,%rax\nret\n";
const ABS: &str = ".globl x\n.set x,0x1234\n";

fn symbol_offset(out: &Elf<'_>, name: &[u8]) -> usize {
    let table = out.sections.iter().find(|s| s.name == b".symtab").unwrap();
    let row = out.symbols.iter().position(|s| s.name == name).unwrap();
    table.offset as usize + 24 * row
}

fn reject(inputs: &[&[u8]], image: &[u8], reason: &str) {
    let e = validate(&Options::default(), inputs, image).unwrap_err();
    assert!(matches!(&e, Error::Contradiction(s) if s.contains(reason)), "{e}");
}

#[test]
fn absolute_definitions_keep_their_values_and_have_no_gc_edges() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let entry = assemble(dir, "entry.o", ENTRY);
    let absolute = assemble(dir, "abs.o", ABS);
    let duplicate = assemble(dir, "duplicate.o", ABS);
    let weak = assemble(dir, "weak.o", ".weak x\n.set x,7\n");
    let conflict = assemble(dir, "conflict.o", ".globl x\n.set x,9\n");
    let inputs = [&entry[..], &weak, &absolute, &duplicate];
    for gc in [false, true] {
        let options = Options { gc_sections: gc, ..Options::default() };
        let image = link(dir, &["entry.o", "weak.o", "abs.o", "duplicate.o"], gc, false);
        assert_eq!(validate(&options, &inputs, &image).unwrap().fields, 1);
        let elf = parse(&image).unwrap();
        let symbol = elf.symbols.iter().find(|s| s.name == b"x").unwrap();
        assert_eq!((symbol.section, symbol.value), (0xfff1, 0x1234));
        if gc {
            continue;
        }
        let offset = symbol_offset(&elf, b"x") + 8;
        let mut bad = image.clone();
        bad[offset] ^= 1;
        reject(&inputs, &bad, "wrong output definition");
        reject(&[&entry, &absolute, &conflict], &image, "duplicate strong");
    }
}

#[test]
fn common_size_and_alignment_can_come_from_different_objects() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let entry = assemble(dir, "entry.o", ENTRY);
    let small = assemble(dir, "a.o", ".comm x,8,32\n");
    let large = assemble(dir, "b.o", ".comm x,24,8\n");
    let invalid = assemble(dir, "bad.o", ".comm x,0,8\n");
    for reverse in [false, true] {
        let mut files = ["entry.o", "a.o", "b.o"];
        let mut inputs = [&entry[..], &small, &large];
        if reverse {
            files.swap(1, 2);
            inputs.swap(1, 2);
        }
        let image = link(dir, &files, false, false);
        validate(&Options::default(), &inputs, &image).unwrap();
        let elf = parse(&image).unwrap();
        let x = elf.symbols.iter().find(|s| s.name == b"x").unwrap();
        assert_eq!((x.size, x.value % 32), (24, 0));
        let record = symbol_offset(&elf, b"x");
        for (at, value) in [(record + 8, x.value + 8), (record + 16, 8)] {
            let mut bad = image.clone();
            bad[at..at + 8].copy_from_slice(&value.to_le_bytes());
            reject(&inputs, &bad, "wrong COMMON definition");
        }
        assert!(matches!(validate(&Options::default(), &[&entry, &invalid], &image), Err(Error::Unsupported(_))));
    }
}

#[test]
fn common_is_stronger_than_weak_but_not_a_regular_definition() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let entry = assemble(dir, "entry.o", ENTRY);
    let tentative = assemble(dir, "tentative.o", ".comm x,8,8\n");
    for binding in ["weak", "globl"] {
        let provider = assemble(
            dir,
            "provider.o",
            &format!(".data\n.balign 8\n.{binding} x\n.type x,@object\nx: .quad 5\n.size x,8\n"),
        );
        for reverse in [false, true] {
            let mut names = ["entry.o", "tentative.o", "provider.o"];
            let mut inputs = [&entry[..], &tentative, &provider];
            if reverse {
                names.swap(1, 2);
                inputs.swap(1, 2);
            }
            let image = link(dir, &names, false, false);
            validate(&Options::default(), &inputs, &image).unwrap();
            let elf = parse(&image).unwrap();
            let x = elf.symbols.iter().find(|s| s.name == b"x").unwrap();
            assert_eq!(elf.sections[x.section].name, if binding == "weak" { &b".bss"[..] } else { b".data" });
        }
    }
    run(dir, Command::new("ar").args(["rcs", "provider.a", "provider.o"]));
    let archive = fs::read(dir.join("provider.a")).unwrap();
    let image = link(dir, &["entry.o", "tentative.o", "provider.a"], false, false);
    validate(&Options::default(), &[&entry, &tentative, &archive], &image).unwrap();
}

#[test]
fn independent_slot_order_is_legal_but_overlap_and_stale_relocation_are_not() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let entry = assemble(dir, "entry.o", ".text\n.globl _start\n_start: movabs $x,%rax\nmovabs $y,%rcx\nret\n");
    let common = assemble(dir, "common.o", ".comm x,8,8\n.comm y,8,8\n");
    let inputs = [&entry[..], &common];
    let image = link(dir, &["entry.o", "common.o"], false, false);
    validate(&Options::default(), &inputs, &image).unwrap();
    let elf = parse(&image).unwrap();
    let start = elf.sections.iter().find(|s| s.name == b".text").unwrap().offset as usize;
    let x = symbol_offset(&elf, b"x") + 8;
    let y = symbol_offset(&elf, b"y") + 8;
    let mut changed = image.clone();
    changed[x..x + 8].copy_from_slice(&image[y..y + 8]);
    reject(&inputs, &changed, "overlapping COMMON slots");
    changed[y..y + 8].copy_from_slice(&image[x..x + 8]);
    reject(&inputs, &changed, "relocation type 1");
    changed[start + 2..start + 10].copy_from_slice(&image[y..y + 8]);
    changed[start + 12..start + 20].copy_from_slice(&image[x..x + 8]);
    validate(&Options::default(), &inputs, &changed).unwrap();
}

#[test]
fn gc_reaches_individual_common_names_without_retaining_ordinary_bss() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let entry = assemble(dir, "entry.o", ENTRY);
    let common = assemble(dir, "common.o", ".comm x,8,8\n");
    let other = assemble(dir, "other.o", ".comm y,8,8\n.bss\n.globl discard\ndiscard: .zero 8\n");
    let inputs = [&entry[..], &common, &other];
    let image = link(dir, &["entry.o", "common.o", "other.o"], true, false);
    let options = Options { gc_sections: true, ..Options::default() };
    validate(&options, &inputs, &image).unwrap();
    let elf = parse(&image).unwrap();
    assert!(elf.symbols.iter().all(|s| !matches!(s.name, b"y" | b"discard")));
}

#[test]
fn size_fields_follow_the_winner_even_when_stripped() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let caller = assemble(dir, "entry.o", ".globl _start\n_start: ret\n.long x@SIZE+4\n.quad x@SIZE-2\n");
    let weak = assemble(dir, "weak.o", ".data\n.weak x\n.type x,@object\nx: .zero 3\n.size x,3\n");
    let strong = assemble(dir, "strong.o", ".data\n.globl x\n.type x,@object\nx: .zero 8\n.size x,8\n");
    let inputs = [&caller[..], &weak, &strong];
    for gc in [false, true] {
        for stripped in [false, true] {
            let opts = Options { gc_sections: gc, stripped, ..Options::default() };
            let image = link(dir, &["entry.o", "weak.o", "strong.o"], gc, stripped);
            let coverage = validate(&opts, &inputs, &image).unwrap();
            assert_eq!(coverage.fields, 2);
            for kind in [32, 33] {
                assert_eq!(coverage.checked[&kind]["field"], 1);
            }
            let elf = parse(&image).unwrap();
            let text = elf.sections.iter().find(|s| s.name == b".text").unwrap();
            let start = text.offset as usize + 1;
            assert_eq!(&image[start..start + 4], &12u32.to_le_bytes());
            assert_eq!(&image[start + 4..start + 12], &6u64.to_le_bytes());
            for (offset, size) in [(0, 7), (4, 1), (11, 1)] {
                let mut stale = image.clone();
                stale[start + offset] = size;
                let result = validate(&opts, &inputs, &stale);
                assert!(matches!(&result, Err(Error::Contradiction(e)) if e.contains("relocation type")), "{result:?}");
            }
        }
    }
}

#[test]
fn size_uses_the_largest_common_declaration() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let entry = assemble(dir, "entry.o", ".globl _start\n_start: ret\n.quad x@SIZE\n");
    let small = assemble(dir, "a.o", ".comm x,8,32\n");
    let large = assemble(dir, "b.o", ".comm x,24,8\n");
    let inputs = [&entry[..], &small, &large];
    let mut image = link(dir, &["entry.o", "a.o", "b.o"], false, false);
    validate(&Options::default(), &inputs, &image).unwrap();
    let elf = parse(&image).unwrap();
    let at = elf.sections.iter().find(|s| s.name == b".text").unwrap().offset as usize + 1;
    image[at] = 8;
    reject(&inputs, &image, "relocation type 33");
}
