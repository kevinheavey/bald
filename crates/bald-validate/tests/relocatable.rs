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

fn check_partial(dir: &Path, args: &[&str], code: i32) -> serde_json::Value {
    let output =
        Command::new(env!("CARGO_BIN_EXE_bald-validate")).current_dir(dir).arg("--json").args(args).output().unwrap();
    let report: serde_json::Value = serde_json::from_slice(&output.stdout).unwrap();
    assert_eq!(output.status.code(), Some(code), "{args:?}: {report}");
    report
}

#[test]
fn partial_archive_selection_survives_snapshot_replay_and_the_final_link() {
    use bald_validate_capture::Record;
    use std::os::unix::fs::symlink;
    for thin in [false, true] {
        let tmp = tempfile::tempdir().unwrap();
        let dir = tmp.path();
        let driver = dir.join("ld.bfd");
        let bald = std::env::var_os("BALD_INTERNAL_TEST_GC_LINKER");
        let ld = bald.as_deref().map_or(Path::new("/usr/bin/ld.bfd"), Path::new);
        symlink(fs::canonicalize(ld).unwrap(), &driver).unwrap();
        assemble(dir, "a.o", FIRST);
        let mut b = assemble(dir, "b.o", SECOND);
        assemble(dir, "unused.o", ".text\n.globl unused\nunused: ret\n");
        let ar = || {
            run(dir, Command::new("ar").args([if thin { "crsT" } else { "crs" }, "libmembers.a", "unused.o", "b.o"]));
        };
        ar();
        // A -l before -r still searches archives only.
        fs::write(dir.join("libmembers.so"), "not a library").unwrap();
        let mut args = vec!["a.o", "-L.", "-lmembers", "-r", "-o", "joined.o"];
        if bald.is_some() {
            args.extend(["--no-fork", "--no-incremental"]);
        }
        let argv = args.iter().map(|a| a.to_string()).collect();
        let capture = Record { cwd: dir.into(), argv, environment: Default::default() }.prepare(&driver).unwrap();
        run(dir, Command::new(&driver).args(&args));
        let pin = capture.seal(&dir.join("saved")).unwrap();
        let mut cli = vec!["--invocation", "ld.bfd"];
        cli.extend(args);
        let report = check_partial(dir, &cli, 0);
        let member = &report["profile"]["origins"][1]["archive_member"];
        assert_eq!(member["name"], "b.o");
        assert_eq!(member["index"], 1);
        assert_eq!(member["thin"], thin);
        assert_eq!(report["counts"]["retained_relocations"], 7);
        assert_eq!(report["counts"]["symbols"], 9);
        let direct = ["--relocatable", "joined.o", "a.o", "libmembers.a"];
        if !thin {
            assert_eq!(check_partial(dir, &direct, 0)["counts"], report["counts"]);
        }
        let joined = fs::read(dir.join("joined.o")).unwrap();
        let extra =
            assemble(dir, "extra.o", ".data\n.globl extra\nextra: .long 3\n.section .note.GNU-stack,\"\",@progbits\n");
        let image = link(dir, &["joined.o", "extra.o"], false, false);
        validate(&Options::default(), &[&joined, &extra], &image).unwrap();

        // Same archive index, symbol set, file size and valid instructions.
        // Only the member's constant changed after the original partial link.
        let at = section(&parse(&b).unwrap(), b".data").offset as usize + 8;
        b[at] ^= 1;
        fs::write(dir.join("b.o"), b).unwrap();
        if !thin {
            ar();
            check_partial(dir, &direct, 1);
        }
        let invalid = check_partial(dir, &cli, 1);
        assert!(invalid["first_failure"].as_str().unwrap().contains("changed contribution bytes"));
        fs::remove_file(dir.join("libmembers.a")).unwrap();
        fs::remove_file(dir.join("b.o")).unwrap();
        fs::remove_file(dir.join("joined.o")).unwrap();
        assert_eq!(check_partial(dir, &["--replay-capture", "saved", &pin], 0)["counts"], report["counts"]);
    }
}

#[test]
fn partial_archive_has_no_entry_demand_and_retains_undefined_names_in_gnu_order() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let (a, b, joined) = fixture(dir);
    run(dir, Command::new("ar").args(["crs", "start.a", "a.o"]));
    run(dir, Command::new("ar").args(["crs", "lib.a", "b.o"]));
    // The same inputs in backward order have different legal outputs
    // in the GNU and LLD personalities. Never choose by looking at either.
    let unresolved = combine(dir, &["a.o"]);
    fs::write(dir.join("both.o"), &joined).unwrap();
    let gnu = ["--invocation", "ld.bfd", "--relocatable", "lib.a", "a.o", "-o", "joined.o"];
    let lld = ["--invocation", "ld.lld", "-r", "lib.a", "a.o", "-o", "both.o"];
    check_partial(dir, &gnu, 0);
    check_partial(dir, &lld, 0);
    fs::write(dir.join("joined.o"), &joined).unwrap();
    fs::write(dir.join("both.o"), &unresolved).unwrap();
    check_partial(dir, &gnu, 1);
    check_partial(dir, &lld, 1);
    let without_start = combine(dir, &["b.o", "start.a"]);
    let archive = fs::read(dir.join("start.a")).unwrap();
    partial(&[&b, &archive], &without_start).unwrap();
    assert!(matches!(partial(&[&b, &a], &without_start), Err(Error::Contradiction(_))));
    for flag in ["--gc-sections", "--strip-all", "--icf=all", "--pie", "--shared", "--build-id=sha1"] {
        check_partial(dir, &["--invocation", "ld.bfd", "-r", flag, "-o", "joined.o", "b.o", "start.a"], 2);
    }
}

#[test]
fn partial_stack_marker_and_retained_target_follow_the_command() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let (_, _, mut joined) = fixture(dir);
    let at = section(&parse(&joined).unwrap(), b".rela.rodata").offset as usize + 16;
    joined[at] ^= 1;
    fs::write(dir.join("joined.o"), joined).unwrap();
    for args in [
        &["--relocatable", "joined.o", "a.o", "b.o"][..],
        &["--invocation", "ld.bfd", "-r", "a.o", "b.o", "-o", "joined.o"],
    ] {
        assert!(check_partial(dir, args, 1)["first_failure"].as_str().unwrap().contains("retained relocation addend"));
    }
    assemble(dir, "a.o", ".globl _start\n_start: ret\n.section .note.GNU-stack,\"\",@progbits\n");
    for note in ["", ".section .note.GNU-stack,\"x\",@progbits\n"] {
        assemble(dir, "other.o", &format!(".text\nret\n{note}"));
        let mut bytes = combine(dir, &["a.o", "other.o"]);
        let index = parse(&bytes).unwrap().sections.iter().position(|s| s.name == b".note.GNU-stack").unwrap();
        let at = u64::from_le_bytes(bytes[40..48].try_into().unwrap()) as usize + index * 64 + 8;
        let gnu = ["--invocation", "ld.bfd", "-r", "-o", "joined.o", "a.o", "other.o"];
        let lld = ["--invocation", "ld.lld", "-r", "-o", "joined.o", "a.o", "other.o"];
        for marker in [4, 0] {
            bytes[at] = marker;
            fs::write(dir.join("joined.o"), &bytes).unwrap();
            check_partial(dir, &gnu, i32::from(marker != 4));
            check_partial(dir, &lld, i32::from(marker != 0));
            let mut final_image = link(dir, &["joined.o"], false, false);
            let options = Options { driver: Some(bald_validate_invocation::Driver::Gnu), ..Options::default() };
            validate(&options, &[&bytes], &final_image).unwrap();
            let elf = parse(&final_image).unwrap();
            let stack = elf.segments.iter().position(|s| s.kind == 0x6474_e551).unwrap();
            assert_eq!(elf.segments[stack].flags & 1, u32::from(marker == 4));
            let flag = elf.phoff as usize + stack * 56 + 4;
            final_image[flag] ^= 1;
            assert!(matches!(validate(&options, &[&bytes], &final_image), Err(FinalError::Contradiction(_))));
        }
    }
}

#[test]
fn discarded_comdat_copy_can_leave_undefined_globals_but_never_definitions() {
    use std::os::unix::process::CommandExt;
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let source = r#"
.section .text.pick,"axG",@progbits,pick,comdat
.weak pick
.type pick,@function
pick: ret
.size pick,.-pick
.globl unique
.type unique,@function
unique: ret
.size unique,.-unique
.section .note.GNU-stack,"",@progbits
"#;
    assemble(dir, "a.o", &source.replace("unique", "only_a"));
    let bald = std::env::var_os("BALD_INTERNAL_TEST_GC_LINKER").is_some();
    let b = source.replace("unique", "only_b");
    assemble(dir, "b.o", &if bald { b.replace(".globl", ".weak") } else { b });
    for driver in ["ld.bfd", "ld.lld"] {
        if driver == "ld.lld" && !bald {
            continue;
        }
        for (first, second, lost, binding) in
            [("a.o", "b.o", "only_b", if bald { 2 } else { 1 }), ("b.o", "a.o", "only_a", 1)]
        {
            let args = ["-r", "-o", "joined.o", first, second];
            run(dir, linker().arg0(driver).args(args));
            let mut cli = vec!["--invocation", driver];
            cli.extend(args);
            check_partial(dir, &cli, 0);
            let mut output = fs::read(dir.join("joined.o")).unwrap();
            let image = parse(&output).unwrap();
            let lost = image.symbols.iter().position(|s| s.name == lost.as_bytes());
            let mut other = cli.clone();
            other[1] = if driver == "ld.bfd" { "ld.lld" } else { "ld.bfd" };
            check_partial(dir, &other, if binding == 2 { 0 } else { 1 });
            if driver == "ld.lld" || binding == 2 {
                let row = lost.unwrap();
                let symbol = image.symbols[row];
                assert_eq!((symbol.bind, symbol.section, symbol.kind), (binding, 0, 2));
                let at = section(&image, b".symtab").offset as usize + 24 * row;
                let winner = image.symbols.iter().find(|s| s.name == b"pick").unwrap().section;
                output[at + 4] ^= 0x30;
                fs::write(dir.join("joined.o"), &output).unwrap();
                check_partial(dir, &cli, 1);
                output[at + 4] ^= 0x30;
                output[at + 6..at + 8].copy_from_slice(&(winner as u16).to_le_bytes());
            } else {
                assert_eq!(lost, None);
                let at = section(&image, b".group").offset as usize + 4;
                output[at..at + 4].fill(0);
            }
            fs::write(dir.join("joined.o"), &output).unwrap();
            check_partial(dir, &cli, 1);
        }
    }
}
