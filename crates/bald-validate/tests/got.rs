#![cfg(all(target_arch = "x86_64", target_os = "linux", not(kani)))]
#![forbid(unsafe_code)]

mod common;

use bald_validate::{Error, Options, validate};
use bald_validate_elf::parse;
use common::{assemble, link, run};
use std::fs;
use std::process::Command;

const NAMES: [&str; 2] = ["entry.o", "body.o"];
const BODY: &str = ".text\n.globl target, decoy\ntarget: mov $7,%eax\nret\ndecoy: mov $9,%eax\nret\n";
const ENTRY: &str = ".text\n.globl _start\n_start: mov target@GOTPCREL(%rip),%r13\ncall *%r13\nret\n";

fn reject(inputs: &[&[u8]], image: &[u8], reason: &str) {
    let err = validate(&Options::default(), inputs, image).unwrap_err();
    assert!(matches!(&err, Error::Contradiction(message) if message.contains(reason)), "{err}");
}

#[test]
fn legal_relaxations_must_reach_the_winner_and_leave_adjacent_bytes_alone() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let entry = assemble(dir, "entry.o", ENTRY);
    let body = assemble(dir, "body.o", BODY);
    let inputs = [&entry[..], &body];
    let image = link(dir, &NAMES, false, false);
    let report = validate(&Options::default(), &inputs, &image).unwrap();
    assert_eq!(report.fields, 1);
    let elf = parse(&image).unwrap();
    let text = elf.sections.iter().find(|s| s.name == b".text").unwrap();
    let at = text.offset as usize;
    let decoy = elf.symbols.iter().find(|s| s.name == b"decoy").unwrap().value;
    let disposition = if image[at + 1] == 0x8d { "direct" } else { "immediate" };
    assert_eq!(report.checked[&42][disposition], 1);
    // Keep a plausible instruction referring to a different live function.
    let wrong = match &image[at..at + 3] {
        [0x4c, 0x8d, 0x2d] => decoy - (text.addr + 7), // Bald LEA
        [0x49, 0xc7, 0xc5] => decoy,                   // GNU ld immediate
        header => panic!("unexpected instruction: {header:x?}"),
    };
    let mut changed = image.clone();
    changed[at + 3..at + 7].copy_from_slice(&u32::try_from(wrong).unwrap().to_le_bytes());
    reject(&inputs, &changed, "expected target");
    for (offset, reason) in [(at + 2, "invalid GOT instruction"), (at + 7, "unrelocated byte")] {
        let mut changed = image.clone();
        changed[offset] ^= 1;
        reject(&inputs, &changed, reason);
    }
    let mut unsupported = entry.clone();
    let offset = parse(&entry).unwrap().sections.iter().find(|s| s.name == b".text").unwrap().offset as usize;
    unsupported[offset + 1] = 0x89; // store through the GOT
    assert!(matches!(validate(&Options::default(), &[&unsupported, &body], &image), Err(Error::Unsupported(_))));
}

#[test]
fn gcc_pic_load_call_and_tail_jump() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    for (source, definition) in [
        ("extern int target; int _start(void) { return target; }", ".data\n.globl target\ntarget: .long 7\n"),
        ("extern int target(void); int _start(void) { return target() + 3; }", BODY),
        ("extern int target(void); int _start(void) { return target(); }", BODY),
    ] {
        fs::write(dir.join("entry.c"), source).unwrap();
        run(dir, Command::new("gcc").args(["-O2", "-fPIC", "-fno-plt", "-c", "entry.c"]));
        let entry = fs::read(dir.join("entry.o")).unwrap();
        let body = assemble(dir, "body.o", definition);
        assert!(parse(&entry).unwrap().relas.iter().any(|r| bald_validate_got::is_got(r.kind)));
        let image = link(dir, &NAMES, false, false);
        assert_eq!(validate(&Options::default(), &[&entry, &body], &image).unwrap().fields, 1);
    }
}

#[test]
fn unrelaxed_load_needs_an_exact_protected_slot() {
    let Some(linker) = std::env::var_os("BALD_INTERNAL_TEST_GC_LINKER") else {
        eprintln!("skipping: BALD_INTERNAL_TEST_GC_LINKER is not set");
        return;
    };
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let entry = assemble(dir, "entry.o", ENTRY);
    let body = assemble(dir, "body.o", BODY);
    let inputs = [&entry[..], &body];
    run(
        dir,
        Command::new(fs::canonicalize(linker).unwrap()).args([
            "--no-fork",
            "--no-incremental",
            "-static",
            "--build-id=none",
            "--no-relax",
            "-e",
            "_start",
            "-o",
            "out",
            "entry.o",
            "body.o",
        ]),
    );
    let image = fs::read(dir.join("out")).unwrap();
    assert_eq!(validate(&Options::default(), &inputs, &image).unwrap().fields, 1);
    let elf = parse(&image).unwrap();
    assert_eq!(validate(&Options::default(), &inputs, &image).unwrap().checked[&42]["got_slot"], 1);
    let offset = |name: &[u8]| elf.sections.iter().find(|s| s.name == name).unwrap().offset as usize;
    let relro = elf.segments.iter().position(|p| p.kind == 0x6474_e552).unwrap();
    for (at, reason) in [
        (offset(b".text"), "invalid GOT instruction"),
        (offset(b".text") + 3, "invalid GOT slot"),
        (offset(b".got"), "expected target"),
        (offset(b".got.plt"), "invalid or duplicate .got.plt"),
        (elf.phoff as usize + 56 * relro + 4, "invalid PT_GNU_RELRO"),
    ] {
        let mut changed = image.clone();
        changed[at] ^= 1;
        reject(&inputs, &changed, reason);
    }
}

// Regression for 4ab99baeb1. The last byte of movb happens to resemble
// REX.WR, but it belongs to an entirely different instruction.
#[test]
fn legacy_gotpcrel_does_not_own_the_previous_immediate() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    fs::write(
        dir.join("entry.s"),
        r#"
.text
.globl _start
_start: xor %edx,%edx
movb $0x4c,%dl
movl data@GOTPCREL(%rip),%ecx
ret
.data
data:.long 1
"#,
    )
    .unwrap();
    run(dir, Command::new("as").args(["--64", "-mrelax-relocations=no", "-o", "entry.o", "entry.s"]));
    let object = fs::read(dir.join("entry.o")).unwrap();
    let input = parse(&object).unwrap();
    assert_eq!(input.relas.len(), 1);
    assert_eq!((input.relas[0].kind, input.relas[0].offset), (9, 6));
    let mut image = link(dir, &["entry.o"], false, false);
    let output = parse(&image).unwrap();
    let text = output.sections.iter().find(|s| s.name == b".text").unwrap();
    let target = output.sections.iter().find(|s| s.name == b".data").unwrap().addr;
    let start = text.offset as usize;
    assert_eq!(&text.data[2..6], &[0xb2, 0x4c, 0x8d, 0x0d]);
    assert_eq!(validate(&Options::default(), &[&object], &image).unwrap().fields, 1);
    // Reproduce the obsolete immediate rewrite with the correct target.
    image[start + 3..start + 6].copy_from_slice(&[0x49, 0xc7, 0xc1]);
    image[start + 6..start + 10].copy_from_slice(&u32::try_from(target).unwrap().to_le_bytes());
    reject(&[&object], &image, "unrelocated byte at 0x3 expected 0x4c, found 0x49");
}
