#![cfg(all(target_arch = "x86_64", target_os = "linux", not(kani)))]
#![forbid(unsafe_code)]

//! Verify the partial link and the later consumer of the resulting ET_REL
//! independently. These run with either GNU ld or the candidate linker.
mod common;

use bald_validate::{Error as FinalError, Options, validate};
use bald_validate_elf::{Elf, Section, parse};
use bald_validate_relocatable::{Coverage, Error, validate as partial};
use common::{assemble, link, run};
use std::fs;
use std::path::Path;
use std::process::Command;

const FIRST: &str = r#"
.text
.globl _start
.type _start,@function
_start:
  call helper
  add local(%rip),%eax
  add extra(%rip),%eax
  mov %eax,%edi
  mov $60,%eax
  syscall
.size _start,.-_start
.data
.globl source
.type source,@object
source: .quad helper+1
.size source,.-source
.local local
.type local,@object
local: .long 7
.size local,.-local
.section .rodata,"a",@progbits
.byte 5
.bss
.local shadow
shadow: .zero 8
.section .note.GNU-stack,"",@progbits
"#;

const SECOND: &str = r#"
.text
.p2align 3
.globl helper,helper_copy
.type helper,@function
helper_copy:
helper:
  mov local(%rip),%eax
  ret
.size helper,.-helper
.data
.p2align 3
.quad .text+1
.local local
.type local,@object
local: .long 9
.size local,.-local
.section .rodata,"a",@progbits
.p2align 3
.quad local+2
.bss
.p2align 4
.local shadow
shadow: .zero 8
.section .note.GNU-stack,"",@progbits
"#;

fn linker() -> Command {
    if let Some(path) = std::env::var_os("BALD_INTERNAL_TEST_GC_LINKER") {
        let mut cmd = Command::new(fs::canonicalize(path).unwrap());
        cmd.args(["--no-fork", "--threads=1", "--no-incremental"]);
        cmd
    } else {
        Command::new("ld.bfd")
    }
}

fn combine(dir: &Path, inputs: &[&str]) -> Vec<u8> {
    run(dir, linker().args(["-r", "-o", "joined.o"]).args(inputs));
    fs::read(dir.join("joined.o")).unwrap()
}

fn emit(dir: &Path, inputs: &[&str]) -> Vec<u8> {
    run(
        dir,
        linker()
            .args([
                "-static",
                "--no-gc-sections",
                "--emit-relocs",
                "--build-id=none",
                "-z",
                "separate-code",
                "-e",
                "_start",
                "-o",
                "executable",
            ])
            .args(inputs),
    );
    fs::read(dir.join("executable")).unwrap()
}

fn section<'a>(elf: &Elf<'a>, name: &[u8]) -> Section<'a> {
    *elf.sections.iter().find(|s| s.name == name).unwrap()
}

fn fixture(dir: &Path) -> (Vec<u8>, Vec<u8>, Vec<u8>) {
    let a = assemble(dir, "a.o", FIRST);
    let b = assemble(dir, "b.o", SECOND);
    let joined = combine(dir, &["a.o", "b.o"]);
    let report = partial(&[&a, &b], &joined).unwrap();
    assert_eq!(report, Coverage { sections: 8, fields: 7, symbols: 9, bytes: 82 });
    (a, b, joined)
}

#[test]
fn a_zero_initial_field_cannot_hide_a_stale_addend_from_the_second_link() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let (a, b, joined) = fixture(dir);
    let extra =
        assemble(dir, "extra.o", ".data\n.globl extra\nextra: .long 3\n.section .note.GNU-stack,\"\",@progbits\n");
    let image = link(dir, &["joined.o", "extra.o"], false, false);
    let opts = Options::default();
    let report = validate(&opts, &[&joined, &extra], &image).unwrap();
    assert_eq!((report.sections, report.fields, report.bytes), (5, 7, 111));

    // The field moves to +8 in .rodata. Its section-symbol target has
    // moved by +16 in .data, so the final explicit addend must be 10+16.
    let elf = parse(&joined).unwrap();
    let site = section(&elf, b".rodata");
    let table = section(&elf, b".rela.rodata");
    assert_eq!(&site.data[8..16], &[0; 8]);
    assert_eq!(table.data.len(), 24);
    assert_eq!(&table.data[..8], &8u64.to_le_bytes());
    assert_eq!(&table.data[16..], &26i64.to_le_bytes());
    let mut stale = joined.clone();
    let at = table.offset as usize + 16;
    stale[at..at + 8].copy_from_slice(&10i64.to_le_bytes());
    assert!(
        matches!(partial(&[&a,&b],&stale),Err(Error::Contradiction(s)) if s.contains("wrong retained relocation addend"))
    );
    fs::write(dir.join("stale.o"), &stale).unwrap();
    let cli = |name: &str| {
        Command::new(env!("CARGO_BIN_EXE_bald-validate"))
            .current_dir(dir)
            .args(["--relocatable", name, "a.o", "b.o"])
            .output()
            .unwrap()
    };
    assert!(cli("joined.o").status.success());
    let invalid = cli("stale.o");
    assert_eq!(invalid.status.code(), Some(1));
    assert!(String::from_utf8_lossy(&invalid.stderr).contains("wrong retained relocation addend"));

    // A perfectly faithful final link of the damaged object inherits
    // its wrong address. Checking only that last translation misses it.
    let wrong = link(dir, &["stale.o", "extra.o"], false, false);
    validate(&opts, &[&stale, &extra], &wrong).unwrap();
    assert!(
        matches!(validate(&opts,&[&joined,&extra],&wrong), Err(FinalError::Contradiction(s)) if s.contains("relocation type 1"))
    );

    // Shift both sections a second time. Track the original .data+10
    // through .data+26 in joined.o to .data+34 in the executable.
    let prefix = assemble(
        dir,
        "prefix.o",
        ".data\n.quad 42\n.section .rodata,\"a\",@progbits\n.quad 17\n.section .note.GNU-stack,\"\",@progbits\n",
    );
    let opts = Options { emit_relocs: true, ..Options::default() };
    let final_link = |name: &str, input: &[u8], addend: u64| {
        let image = emit(dir, &["prefix.o", name, "extra.o"]);
        let report = validate(&opts, &[&prefix, input, &extra], &image).unwrap();
        assert_eq!((report.fields, report.retained_fields), (7, 7));
        let out = parse(&image).unwrap();
        let data = section(&out, b".data");
        let site = section(&out, b".rodata");
        let table = section(&out, b".rela.rodata");
        assert_eq!(table.data.len(), 24);
        assert_eq!(&table.data[..8], &(site.addr + 16).to_le_bytes());
        assert_eq!(&table.data[16..], &addend.to_le_bytes());
        let row = u32::from_le_bytes(table.data[12..16].try_into().unwrap()) as usize;
        assert_eq!((out.symbols[row].kind, out.symbols[row].value), (3, data.addr));
        assert_eq!(&site.data[16..24], &(data.addr + addend).to_le_bytes());
        image
    };
    final_link("joined.o", &joined, 34);
    // Re-linking the stale object moves its retained row and the actual
    // pointer together. They agree with each other but violate the input.
    let coupled = final_link("stale.o", &stale, 18);
    let result = validate(&opts, &[&prefix, &joined, &extra], &coupled);
    assert!(matches!(result, Err(FinalError::Contradiction(s)) if s.contains("relocation type 1")));
}

#[test]
fn renumbered_sites_symbols_contents_and_padding_are_separate_obligations() {
    let tmp = tempfile::tempdir().unwrap();
    let (a, b, joined) = fixture(tmp.path());
    let elf = parse(&joined).unwrap();
    let reject = |at: usize, bytes: &[u8], why: &str| {
        let mut changed = joined.clone();
        let range = at..at + bytes.len();
        assert_ne!(&changed[range.clone()], bytes);
        changed[range].copy_from_slice(bytes);
        let result = partial(&[&a, &b], &changed);
        assert!(matches!(&result,Err(Error::Contradiction(s)) if s.contains(why)), "expected {why}, got {result:?}");
    };
    let text = section(&elf, b".text").offset as usize;
    reject(text + 1, &[1], "changed contribution bytes");
    reject(text + 26, &[0xf1], "alignment padding");
    let data = section(&elf, b".data").offset as usize;
    reject(data + 12, &[1], "alignment padding");
    let relas = section(&elf, b".rela.text");
    let at = relas.offset as usize;
    // A site may be in bounds and non-overlapping but in the wrong input.
    reject(at + 72, &19u64.to_le_bytes(), "missing retained relocation");
    reject(at + 72, &relas.data[..8], "duplicate retained relocation site");
    let shoff = u64::from_le_bytes(joined[40..48].try_into().unwrap()) as usize;
    let index = elf.sections.iter().position(|s| s.name == b".rela.text").unwrap();
    // Drop the last record without changing a single allocated byte.
    reject(shoff + 64 * index + 32, &(relas.size - 24).to_le_bytes(), "missing retained relocation");
    reject(at + 8, &2u32.to_le_bytes(), "type or symbol");
    let row = |name: &[u8]| elf.symbols.iter().position(|s| s.name == name).unwrap();
    let alias = row(b"helper_copy");
    assert_eq!(elf.symbols[row(b"helper")].value, elf.symbols[alias].value);
    reject(at + 12, &(alias as u32).to_le_bytes(), "type or symbol");
    let symtab = section(&elf, b".symtab").offset as usize;
    reject(symtab + alias * 24 + 8, &0u64.to_le_bytes(), "symbol inventory");

    // Neither the symbol row number nor the order of RELAs has meaning.
    let mut renumbered = joined.clone();
    let extra = row(b"extra");
    for i in 0..24 {
        renumbered.swap(symtab + alias * 24 + i, symtab + extra * 24 + i);
    }
    let extra_site = at + 2 * 24 + 12;
    assert_eq!(&joined[extra_site..extra_site + 4], &(extra as u32).to_le_bytes());
    renumbered[extra_site..extra_site + 4].copy_from_slice(&(alias as u32).to_le_bytes());
    renumbered[at..at + relas.data.len()].rotate_left(24);
    partial(&[&a, &b], &renumbered).unwrap();
}

#[test]
fn repeated_input_locals_with_the_same_spelling_retain_distinct_targets() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let input = assemble(
        dir,
        "local.o",
        r#"
.data
.type mine,@object
.local mine
mine: .quad 5
.reloc ., R_X86_64_64, mine+1
.quad 0
.section .note.GNU-stack,"",@progbits
"#,
    );
    let mut joined = combine(dir, &["local.o", "local.o"]);
    let inputs = [input.as_slice(), input.as_slice()];
    assert_eq!(partial(&inputs, &joined), Ok(Coverage { sections: 2, fields: 2, symbols: 2, bytes: 32 }));
    let elf = parse(&joined).unwrap();
    let table = section(&elf, b".rela.data").offset as usize;
    let first = elf.symbols[elf.relas[0].symbol];
    let last = elf.symbols[elf.relas[1].symbol];
    assert_eq!(first.name, last.name);
    assert_ne!(first.value, last.value);
    joined.copy_within(table + 12..table + 16, table + 24 + 12);
    assert!(matches!(partial(&inputs,&joined),Err(Error::Contradiction(s)) if s.contains("type or symbol")));
}

#[test]
fn compiler_sections_and_unwind_relocations_survive_both_stages() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let a = "static int value = 5; int f(int x) {return x + value;}\n";
    let b = "int f(int); static int value = 15; int g(int x) {return f(x) - value;}\n";
    fs::write(dir.join("a.c"), a).unwrap();
    fs::write(dir.join("b.c"), b).unwrap();
    run(
        dir,
        Command::new("gcc").args([
            "-O0",
            "-c",
            "-ffunction-sections",
            "-fdata-sections",
            "-fasynchronous-unwind-tables",
            "-fno-stack-protector",
            "-fcf-protection=none",
            "-fno-pie",
            "a.c",
            "b.c",
        ]),
    );
    let a = fs::read(dir.join("a.o")).unwrap();
    let b = fs::read(dir.join("b.o")).unwrap();
    let mut joined = combine(dir, &["a.o", "b.o"]);
    let report = partial(&[&a, &b], &joined).unwrap();
    assert_eq!((report.sections, report.fields, report.symbols), (6, 5, 4));
    let entry = assemble(
        dir,
        "entry.o",
        r#"
.text
.global _start
_start:
mov $1,%edi
call g
mov %eax,%edi
mov $60,%eax
syscall
.section .note.GNU-stack,"",@progbits
"#,
    );
    let mut image = emit(dir, &["entry.o", "joined.o"]);
    let opts = Options { emit_relocs: true, ..Options::default() };
    let objects = [entry.as_slice(), joined.as_slice()];
    let report = validate(&opts, &objects, &image).unwrap();
    assert_eq!((report.fields, report.frames, report.retained_fields), (4, 2, 6));
    // The FDE positions may change after sharing a CIE. Damage only
    // the retained row, leaving the live unwind records intact.
    let at = section(&parse(&image).unwrap(), b".rela.eh_frame").offset as usize + 24 + 16;
    image[at] ^= 1;
    assert!(
        matches!(validate(&opts,&objects,&image),Err(FinalError::Contradiction(s)) if s.contains("retained relocation addend"))
    );

    let elf = parse(&joined).unwrap();
    let table = section(&elf, b".rela.eh_frame");
    assert_eq!(table.data.len(), 48);
    let addend = table.offset as usize + 24 + 16;
    joined[addend] ^= 1;
    assert!(
        matches!(partial(&[&a,&b],&joined),Err(Error::Contradiction(s)) if s.contains("retained relocation addend"))
    );
}

#[test]
fn the_strong_definition_supplies_the_public_value_after_concatenation() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let weak = assemble(
        dir,
        "weak.o",
        r#"
.text
.weak pick
.type pick,@function
pick: mov $7,%eax
ret
.size pick,.-pick
.data
.globl pointer
pointer: .quad pick
.section .note.GNU-stack,"",@progbits
"#,
    );
    let strong = assemble(
        dir,
        "strong.o",
        r#"
.text
.globl pick
.type pick,@function
pick: mov $9,%eax
ret
.size pick,.-pick
.section .note.GNU-stack,"",@progbits
"#,
    );
    let mut joined = combine(dir, &["weak.o", "strong.o"]);
    let inputs = [weak.as_slice(), strong.as_slice()];
    assert_eq!(partial(&inputs, &joined), Ok(Coverage { sections: 3, fields: 1, symbols: 2, bytes: 20 }));
    let elf = parse(&joined).unwrap();
    let row = elf.symbols.iter().position(|s| s.name == b"pick").unwrap();
    assert_eq!(elf.symbols[row].value, 6);
    let value = section(&elf, b".symtab").offset as usize + 24 * row + 8;
    joined[value..value + 8].fill(0);
    assert!(matches!(partial(&inputs,&joined),Err(Error::Contradiction(s)) if s.contains("symbol inventory")));
}

#[test]
fn executable_records_must_match_both_the_site_and_the_relocated_bytes() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let (a, b, _) = fixture(dir);
    let extra = assemble(
        dir,
        "extra.o",
        r#"
.data
.globl extra
extra: .long 3
.section .note.GNU-stack,"",@progbits
"#,
    );
    let names = ["a.o", "b.o", "extra.o"];
    let inputs = [a.as_slice(), b.as_slice(), extra.as_slice()];
    let image = emit(dir, &names);
    let opts = Options { emit_relocs: true, ..Options::default() };
    let report = validate(&opts, &inputs, &image).unwrap();
    assert_eq!((report.fields, report.retained_fields), (7, 7));
    run(dir, Command::new(env!("CARGO_BIN_EXE_bald-validate")).args(["--emit-relocs", "executable"]).args(names));
    let out = parse(&image).unwrap();
    let rodata = section(&out, b".rodata");
    let table = section(&out, b".rela.rodata");
    let at = table.offset as usize;
    assert_eq!(&table.data[..8], &(rodata.addr + 8).to_le_bytes());
    let check = |bytes: &[u8], reason: &str| {
        let result = validate(&opts, &inputs, bytes);
        assert!(
            matches!(&result,Err(FinalError::Contradiction(s)) if s.contains(reason)),
            "expected {reason}, got {result:?}"
        );
    };
    // These affect either a retained record or the corresponding
    // allocated bytes. Neither can vouch for the other.
    let mut bad = image.clone();
    bad[at..at + 8].copy_from_slice(&8u64.to_le_bytes());
    check(&bad, "before output section");
    for (index, reason) in [(at + 16, "retained relocation addend"), (rodata.offset as usize + 8, "relocation type 1")]
    {
        let mut bad = image.clone();
        bad[index] ^= 1;
        check(&bad, reason);
    }
    let missing = link(dir, &names, false, false);
    check(&missing, "missing retained relocation");
}
