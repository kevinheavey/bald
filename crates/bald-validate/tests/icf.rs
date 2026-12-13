#![cfg(all(target_arch = "x86_64", target_os = "linux", not(kani)))]
#![forbid(unsafe_code)]

//! Exercise the candidate under deep validation and a second producer
//! locally. No executable is run. In particular the cycle never exits.
use bald_validate::{Coverage, Error, Options, validate};
use bald_validate_elf::parse;
use bald_validate_invocation::Icf::{self, All, Safe};
use std::fs;
use std::path::Path;
use std::process::Command;

const NAMES: [&str; 3] = ["entry.o", "a.o", "b.o"];
const CLI: &str = env!("CARGO_BIN_EXE_bald-validate");
type Inputs = [Vec<u8>; 3];

fn run(dir: &Path, cmd: &mut Command, expected: i32) {
    let out = cmd.current_dir(dir).output().unwrap();
    assert_eq!(out.status.code(), Some(expected), "{cmd:?} {out:?}");
}

fn function(name: &str, body: &str, power: u8) -> String {
    format!(
        r#"
.section .text.{name},"ax",@progbits
.p2align {power}
.globl {name}
.type {name},@function
{name}:
{body}
.size {name},.-{name}
"#
    )
}

fn assemble(dir: &Path, name: &str, source: String) -> Vec<u8> {
    fs::write(dir.join("test.s"), source + "\n.section .note.GNU-stack,\"\",@progbits\n").unwrap();
    run(dir, Command::new("clang").args(["-c", "-o", name, "test.s"]), 0);
    fs::read(dir.join(name)).unwrap()
}

const ENTRY: &str = "call ta\nmov %eax,%ebx\ncall tb\nadd %ebx,%eax\nmov %eax,%edi\nmov $60,%eax\nsyscall";
const CONSTANTS: &str = "\n.section .rodata,\"a\",@progbits\n.globl ra,rb\nra: .long 11\nrb: .long 13\n";
const MARKER: &str = ".addrsig\n";
const MARKED: &str = ".addrsig\n.addrsig_sym ta\n";
const LEAF: &str = "mov ra(%rip),%eax\nret";

fn objects(dir: &Path, entry: &str, marker_a: &str, leaf_b: &str) -> Inputs {
    [
        assemble(dir, "entry.o", function("_start", ENTRY, 0) + CONSTANTS + entry),
        assemble(dir, "a.o", function("ta", "jmp la", 0) + &function("la", LEAF, 0) + marker_a),
        assemble(dir, "b.o", function("tb", "jmp lb", 4) + &function("lb", leaf_b, 0) + MARKER),
    ]
}

fn link(dir: &Path, flags: &[&str]) -> Vec<u8> {
    let mut ld = if let Some(path) = std::env::var_os("BALD_INTERNAL_TEST_GC_LINKER") {
        let mut candidate = Command::new(fs::canonicalize(path).unwrap());
        candidate.args(["--no-fork", "--threads=1", "--no-incremental"]);
        candidate
    } else {
        Command::new("ld.lld")
    };
    run(dir, ld.args(["-static", "--build-id=none", "-e", "_start", "-o", "out"]).args(flags).args(NAMES), 0);
    fs::read(dir.join("out")).unwrap()
}

fn check(objects: &Inputs, out: &[u8], mode: Icf, unique: &[&[u8]]) -> Result<Coverage, Error> {
    validate(
        &Options { icf: Some(mode), keep_unique: unique, ..Options::default() },
        &objects.each_ref().map(Vec::as_slice),
        out,
    )
}

fn reject(result: Result<Coverage, Error>, expected: &str) {
    assert!(matches!(&result,Err(Error::Contradiction(s)) if s.contains(expected)), "{result:?}");
}

fn section(object: &[u8], name: &[u8]) -> usize {
    parse(object).unwrap().sections.iter().find(|s| s.name == name).unwrap().offset as usize
}

#[test]
fn check_proposed_classes_without_requiring_every_possible_fold() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let objects = objects(dir, MARKER, MARKER, LEAF);
    let unfolded = link(dir, &["--icf=none"]);
    let folded = link(dir, &["--icf=safe"]);
    for mode in [Safe, All] {
        let full = check(&objects, &unfolded, mode, &[]).unwrap();
        let coverage = check(&objects, &folded, mode, &[]).unwrap();
        assert_eq!((coverage.sections, coverage.fields, coverage.bytes), (6, 6, 55));
        assert_eq!(coverage, Coverage { folded: 2, ..full });
        assert_eq!(full.folded, 0);
    }
    let text = section(&folded, b".text");
    let mut damaged = folded.clone();
    damaged[text + 23] = 0x42; // ta and tb jointly require 16-byte alignment.
    reject(check(&objects, &damaged, Safe, &[]), "padding");
    let image = parse(&folded).unwrap();
    let base = image.sections.iter().find(|s| s.name == b".text").unwrap().addr;
    let leaf = image.symbols.iter().find(|s| s.name == b"la").unwrap().value;
    for offset in [2, 6] {
        // One relocation and one ordinary byte in the shared code.
        let mut damaged = folded.clone();
        damaged[text + (leaf - base) as usize + offset] ^= 1;
        assert!(matches!(check(&objects, &damaged, Safe, &[]), Err(Error::Contradiction(_))));
    }
}

#[test]
fn same_code_different_referenced_constant() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let original = objects(dir, MARKER, MARKER, LEAF);
    let folded = link(dir, &["--icf=all"]);
    let different = objects(dir, MARKER, MARKER, "mov rb(%rip),%eax\nret");
    let bytes = |o: &Inputs| {
        let i = section(&o[2], b".text.lb");
        o[2][i..i + 7].to_vec()
    };
    assert_eq!(bytes(&original), bytes(&different));
    let correct = link(dir, &["--icf=all"]);
    assert_eq!(check(&different, &correct, All, &[]).unwrap().folded, 0);
    reject(check(&different, &folded, All, &[]), "target class");
    // Make the wrappers share an address but keep their distinct leaf
    // targets. Identical opcode bytes cannot prove the recursive relation.
    let mut bad = correct;
    let image = parse(&bad).unwrap();
    let tb = image.symbols.iter().find(|s| s.name == b"tb").unwrap().value;
    let ta = image.symbols.iter().position(|s| s.name == b"ta").unwrap();
    let at = section(&bad, b".symtab") + ta * 24 + 8;
    bad[at..at + 8].copy_from_slice(&tb.to_le_bytes());
    reject(check(&different, &bad, All, &[]), "target class");

    let mut altered = original;
    let leaf = section(&altered[2], b".text.lb");
    altered[2][leaf + 2] ^= 1; // Explicit-addend RELA overwrites this field.
    assert_eq!(check(&altered, &folded, All, &[]).unwrap().folded, 2);
    altered[2][leaf + 6] ^= 1;
    reject(check(&altered, &folded, All, &[]), "ordinary bytes");
}

#[test]
fn cycle_can_form_one_class() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let mut inputs = objects(dir, MARKER, MARKER, "jmp tb");
    inputs[1] = assemble(dir, "a.o", function("ta", "jmp la", 0) + &function("la", "jmp ta", 0) + MARKER);
    let out = link(dir, &["--icf=safe"]);
    assert_eq!(check(&inputs, &out, Safe, &[]).unwrap().folded, 3);
}

#[test]
fn require_safe_addresses_across_files_including_legacy_objects() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    for (entry, marker, expected) in [(MARKED, MARKER, 1), ("", MARKER, 1), (MARKER, "", 0)] {
        let inputs = objects(dir, entry, marker, LEAF);
        let all = link(dir, &["--icf=all"]);
        let safe = link(dir, &["--icf=safe"]);
        assert_eq!(check(&inputs, &all, All, &[]).unwrap().folded, 2);
        assert_eq!(check(&inputs, &safe, Safe, &[]).unwrap().folded, expected);
        reject(check(&inputs, &all, Safe, &[]), "address-significant");
    }
    let pointer = ".data\n.globl p\np: .quad ta\n";
    let inputs = objects(dir, &format!("{pointer}{MARKED}"), MARKER, LEAF);
    let safe = link(dir, &["--icf=safe"]);
    let all = link(dir, &["--icf=all"]);
    assert_eq!(check(&inputs, &safe, Safe, &[]).unwrap().folded, 1);
    reject(check(&inputs, &all, Safe, &[]), "address-significant");
    let unmarked = objects(dir, &format!("{pointer}{MARKER}"), MARKER, LEAF);
    assert!(
        matches!(check(&unmarked,&all,Safe,&[]),Err(Error::Unsupported(s)) if s.contains("address-insignificance"))
    );
}

#[test]
fn an_opcode_inside_an_immediate_is_not_a_call() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let mut inputs = objects(dir, MARKER, MARKER, LEAF);
    inputs[0] = assemble(
        dir,
        "entry.o",
        function("_start", ".byte 0xb8,0,0,0,0xe8\n.long ta - . - 4\nret", 0) + CONSTANTS + MARKER,
    );
    let all = link(dir, &["--icf=all"]);
    assert_eq!(check(&inputs, &all, All, &[]).unwrap().folded, 2);
    assert!(matches!(check(&inputs,&all,Safe,&[]), Err(Error::Unsupported(s)) if s.contains("address-insignificance")));
}

#[test]
fn malformed_address_significance_is_not_an_empty_table() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let inputs = objects(dir, MARKED, MARKER, LEAF);
    let all = link(dir, &["--icf=all"]);
    let at = section(&inputs[0], b".llvm_addrsig");
    for invalid in [0, 0x7f, 0x80] {
        let mut bad = inputs.clone();
        bad[0][at] = invalid;
        assert!(matches!(check(&bad,&all,Safe,&[]),Err(Error::Unsupported(s)) if s.contains(".llvm_addrsig")));
    }
}

#[test]
fn respect_unique_requests_in_both_frontends() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let inputs = objects(dir, MARKER, MARKER, LEAF);
    let unique = ["--icf=all", "--keep-unique=ta"];
    let invocation =
        ["--invocation", "ld.lld", "--no-incremental", "--build-id=none", "-static", "-e", "_start", "-o", "out"];
    for (flags, status) in [(&unique[..], 0), (&unique[..1], 1)] {
        let out = link(dir, flags);
        if status == 0 {
            assert_eq!(check(&inputs, &out, All, &[b"ta"]).unwrap().folded, 1)
        } else {
            reject(check(&inputs, &out, All, &[b"ta"]), "unique")
        }
        run(dir, Command::new(CLI).args(unique).arg("out").args(NAMES), status);
        run(dir, Command::new(CLI).args(invocation).args(unique).args(NAMES), status);
    }
    run(dir, Command::new(CLI).args(invocation).args(["--icf=safe", "--icf=all"]).args(NAMES), 2);
    run(dir, Command::new(CLI).args(invocation).args(["--icf=safe", "--gc-sections"]).args(NAMES), 2);
}

#[test]
fn compiler_marks_an_escaping_function_pointer() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    fs::write(
        dir.join("entry.c"),
        r#"
const int source = 42;
extern int ta(void), tb(void);
int (*volatile p)(void) = ta;
int _start(void) { return ta() + tb(); }
"#,
    )
    .unwrap();
    for suffix in ["a", "b"] {
        fs::write(
            dir.join(format!("{suffix}.c")),
            format!(
                r#"
extern const int source;
__attribute__((noinline)) int l{suffix}(void) {{ return source + 1; }}
__attribute__((noinline)) int t{suffix}(void) {{ return l{suffix}() + 2; }}
"#
            ),
        )
        .unwrap();
    }
    run(
        dir,
        Command::new("clang").args([
            "-c",
            "-O2",
            "-ffreestanding",
            "-fno-pic",
            "-fno-pie",
            "-ffunction-sections",
            "-fno-asynchronous-unwind-tables",
            "-fno-unwind-tables",
            "-fno-stack-protector",
            "entry.c",
            "a.c",
            "b.c",
        ]),
        0,
    );
    let inputs = NAMES.map(|n| fs::read(dir.join(n)).unwrap());
    let safe = link(dir, &["--icf=safe"]);
    let all = link(dir, &["--icf=all"]);
    assert_eq!(check(&inputs, &safe, Safe, &[]).unwrap().folded, 1);
    assert_eq!(check(&inputs, &all, All, &[]).unwrap().folded, 2);
    reject(check(&inputs, &all, Safe, &[]), "address-significant");
}

#[test]
fn ordinary_link_accepts_only_valid_address_significance_metadata() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let mut inputs = objects(dir, MARKED, MARKER, LEAF);
    let ordinary = link(dir, &["--icf=none"]);
    let verify = |files: &Inputs, out: &[u8]| validate(&Options::default(), &files.each_ref().map(Vec::as_slice), out);
    assert_eq!(verify(&inputs, &ordinary).unwrap().folded, 0);
    let folded = link(dir, &["--icf=all"]);
    assert!(matches!(verify(&inputs, &folded), Err(Error::Contradiction(_))));
    let at = section(&inputs[0], b".llvm_addrsig");
    inputs[0][at] = 0x7f;
    assert!(matches!(verify(&inputs,&ordinary),Err(Error::Unsupported(s)) if s.contains(".llvm_addrsig")));
}
