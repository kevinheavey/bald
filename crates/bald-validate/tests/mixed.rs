#![cfg(all(target_arch = "x86_64", target_os = "linux", not(kani)))]
#![forbid(unsafe_code)]

//! Exercise replacement of mixed code, read-only and writable data in
//! complete ELF images. Keep the unmodified pointer object across edits.
mod common;

use bald_validate::{Coverage, Error, Options, validate, validate_history};
use bald_validate_elf::{Elf, Section, Symbol, parse};
use common::{assemble, link};
use std::fs;
use std::path::Path;
use std::process::Command;

const NAMES: [&str; 5] = ["entry.o", "choose.o", "pointers.o", "left.o", "right.o"];

// Code, initialized data and read-only data each grow by `extra` bytes.
// Each function returns 2 * extra + 3.
fn provider(name: char, extra: usize) -> String {
    format!(
        r#"
.section .text.{name},"ax",@progbits
.globl {name}
.type {name},@function
{name}:
.cfi_startproc
push %rax
.cfi_adjust_cfa_offset 8
pop %rax
.cfi_adjust_cfa_offset -8
mov r{name}(%rip),%eax
add w{name}(%rip),%eax
.fill {extra},1,0x90
ret
.cfi_endproc
.size {name},.-{name}
.section .rodata.{name},"a",@progbits
.globl r{name}
.type r{name},@object
r{name}: .long {extra}+1
.fill {extra},1,0x55
.size r{name},.-r{name}
.section .data.{name},"aw",@progbits
.globl w{name}
.type w{name},@object
w{name}: .long {extra}+2
.fill {extra},1,0xaa
.size w{name},.-w{name}
"#
    )
}

fn inputs(dir: &Path, a: usize, b: usize, swapped: bool, both: bool) -> Vec<Vec<u8>> {
    let entry = r#"
.section .text._start,"ax",@progbits
.globl _start
.type _start,@function
_start:
.cfi_startproc
call choose
mov %eax,%edi
mov $60,%eax
syscall
.cfi_endproc
.size _start,.-_start
.bss
.p2align 3
.globl zero
zero: .zero 8
"#;
    let first = if both { "call *pa(%rip)\nadd %eax,%ebx" } else { "" };
    let choose = format!(
        r#"
.section .text.choose,"ax",@progbits
.globl choose
.type choose,@function
choose:
.cfi_startproc
push %rbx
.cfi_adjust_cfa_offset 8
.cfi_offset %rbx,-16
mov zero(%rip),%ebx
{first}
call *pb(%rip)
add %ebx,%eax
pop %rbx
.cfi_adjust_cfa_offset -8
.cfi_restore %rbx
ret
.fill 40-(.-choose),1,0x90
.cfi_endproc
.size choose,.-choose
"#
    );
    let pointers = r#"
.section .data.pa,"aw",@progbits
.globl pa
pa: .quad a
.section .data.pb,"aw",@progbits
.globl pb
pb: .quad b
"#;
    let mut sources = [entry.into(), choose, pointers.into(), provider('a', a), provider('b', b)];
    if swapped {
        sources.swap(3, 4);
    }
    NAMES
        .into_iter()
        .zip(sources)
        .map(|(name, source)| {
            let path = dir.join(name);
            let source = format!("{source}\n.section .note.GNU-stack,\"\",@progbits\n");
            if fs::read_to_string(path.with_extension("s")).ok().as_deref() == Some(&source) {
                return fs::read(path).unwrap();
            }
            fs::write(path.with_extension("s"), &source).unwrap();
            assemble(dir, name, &source)
        })
        .collect()
}

fn refs(objects: &[Vec<u8>]) -> Vec<&[u8]> {
    objects.iter().map(Vec::as_slice).collect()
}

#[test]
fn fresh_mixed_links_have_the_expected_live_sets() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    for both in [true, false] {
        let objects = inputs(dir, 28, 12, true, both);
        let image = link(dir, &NAMES, true, false);
        let opts = Options { gc_sections: true, ..Options::default() };
        let report = validate(&opts, &refs(&objects), &image).unwrap();
        assert_eq!((report.sections, report.fields, report.frames), if both { (11, 10, 4) } else { (7, 6, 3) });
    }
}

struct Stage {
    objects: Vec<Vec<u8>>,
    image: Vec<u8>,
}

fn check(prior: &[Stage], objects: &[Vec<u8>], image: &[u8]) -> Result<Coverage, Error> {
    let opts = Options { replaced: true, gc_sections: true, ..Options::default() };
    let history = prior.iter().map(|s| (s.image.as_slice(), refs(&s.objects)));
    validate_history(&opts, history, &refs(objects), image)
}

fn section<'a>(elf: &Elf<'a>, name: &[u8]) -> Section<'a> {
    *elf.sections.iter().find(|s| s.name == name).unwrap()
}

fn symbol<'a>(elf: &Elf<'a>, name: &[u8]) -> Symbol<'a> {
    *elf.symbols.iter().find(|s| s.name == name).unwrap()
}

fn file_offset(elf: &Elf<'_>, name: &[u8]) -> usize {
    let sym = symbol(elf, name);
    let s = elf.sections[sym.section];
    (s.offset + sym.value - s.addr) as usize
}

// Each negative control changes one obligation. Require the reason as
// well as a contradiction so an unsupported link can never pass the test.
fn controls(prior: &[Stage], current: &Stage) {
    let n = prior.len();
    let out = parse(&current.image).unwrap();
    let old = parse(&prior[n - 1].image).unwrap();
    let reject = |offset: usize, bytes: &[u8], reason: &str| {
        let mut bad = current.image.clone();
        let range = offset..offset + bytes.len();
        assert_ne!(&bad[range.clone()], bytes);
        bad[range].copy_from_slice(bytes);
        let answer = check(prior, &current.objects, &bad);
        assert!(
            matches!(&answer,Err(Error::Contradiction(s)) if s.contains(reason)),
            "stage {n}, expected {reason}, got {answer:?}"
        );
    };
    match n {
        1 => {
            // The input containing pa did not change. Replaying its
            // previous value points at the now-retired function.
            reject(file_offset(&out, b"pa"), &symbol(&old, b"a").value.to_le_bytes(), "relocation type 1");
            for name in [b"a".as_slice(), b"ra", b"wa"] {
                assert_ne!(symbol(&old, name).value, symbol(&out, name).value);
            }
            let s = section(&out, b".bald.data");
            reject((s.offset + s.size) as usize, &[1], "unexplained bytes outside .bald.data");
        }
        2 | 6 => {
            // A second, smaller edit reuses all three slots. None of the
            // three suffixes is part of the new live contributions.
            for name in [b"a".as_slice(), b"ra", b"wa"] {
                let sym = symbol(&out, name);
                assert_eq!(symbol(&old, name).value, sym.value);
                assert!(symbol(&old, name).size > sym.size);
                reject(file_offset(&out, name) + sym.size as usize, &[0xf1], "unexplained bytes");
            }
        }
        3 => {
            // A second proposal attempts to own pa's bytes as well.
            let table = section(&out, b".symtab");
            let row = out.symbols.iter().position(|s| s.name == b"pb").unwrap();
            reject(table.offset as usize + 24 * row + 8, &symbol(&out, b"pa").value.to_le_bytes(), "overlapping data");
        }
        4 => {
            assert!(out.symbols.iter().all(|s| s.name != b"a"));
            let before = section(&old, b".eh_frame_hdr");
            let after = section(&out, b".eh_frame_hdr");
            assert_eq!(before.addr, after.addr);
            let stale = &before.data[before.data.len() - 8..];
            let delta = i32::from_le_bytes(stale[..4].try_into().unwrap());
            assert_eq!(before.addr.checked_add_signed(delta.into()), Some(symbol(&old, b"a").value));
            reject((after.offset + after.size - 8) as usize, stale, "incorrect or unsorted search entry");
            // The discarded final row is absent from the active table but
            // still in the load. Even a valid copy of another row is wrong.
            let retired = (after.offset + after.size) as usize;
            assert_eq!(&current.image[retired..retired + 8], stale);
            reject(retired, &after.data[after.data.len() - 8..], "unexplained retired unwind rows");
            let frame = section(&out, b".eh_frame");
            reject((frame.offset + frame.size) as usize, &[1], "invalid incremental frame spare");
            // A complete clear is also valid. A subsequent image cannot
            // restore a retired row from before that reset.
            let mut clear = Stage { objects: current.objects.clone(), image: current.image.clone() };
            clear.image[retired..retired + 8].fill(0);
            check(prior, &clear.objects, &clear.image).unwrap();
            let combined = prior.iter().chain([&clear]).map(|s| (s.image.as_slice(), refs(&s.objects)));
            let opts = Options { replaced: true, gc_sections: true, ..Options::default() };
            let answer = validate_history(&opts, combined, &refs(&current.objects), &current.image);
            assert!(matches!(&answer, Err(Error::Contradiction(s)) if s.contains("unexplained retired unwind rows")));
        }
        5 => {
            let removed = parse(&prior[3].image).unwrap();
            assert_ne!(symbol(&removed, b"pa").value, symbol(&out, b"pa").value);
            // The old pointer is now inactive data. Both it and the
            // current relocated pointer have separate obligations.
            reject(file_offset(&removed, b"pa"), &[0x17], "unexplained bytes");
            reject(file_offset(&out, b"pa"), &symbol(&removed, b"a").value.to_le_bytes(), "relocation type 1");
        }
        _ => {}
    }
}

#[test]
fn mixed_replacements_check_each_prior_image_and_each_retired_range() {
    let Some(linker) = std::env::var_os("BALD_INTERNAL_TEST_GC_LINKER") else {
        eprintln!("skipping: BALD_INTERNAL_TEST_GC_LINKER is not set");
        return;
    };
    let linker = fs::canonicalize(linker).unwrap();
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let mut history = Vec::new();
    for (n, (a, b)) in
        [(0, 16), (96, 16), (32, 16), (28, 12), (28, 12), (28, 12), (8, 12), (24, 12)].into_iter().enumerate()
    {
        // Swap the owners in stage 3, withdraw the only reference to
        // a in stage 4, restore it in stage 5, then edit twice more.
        let both = n != 4;
        let objects = inputs(dir, a, b, n >= 3, both);
        let run = Command::new(&linker)
            .current_dir(dir)
            .env("BALD_CACHE", dir.join("cache"))
            .env("BALD_INTERNAL_REPLACE_SPACING", "0")
            .args([
                "--incremental",
                "--no-fork",
                "--threads=1",
                "--stats",
                "-static",
                "--eh-frame-hdr",
                "--gc-sections",
                "--build-id=none",
                "-e",
                "_start",
                "-o",
                "out",
            ])
            .args(NAMES)
            .output()
            .unwrap();
        let marker = if n == 0 { "bald:  startup:" } else { "bald: replace-link:" };
        let log = String::from_utf8_lossy(&run.stderr);
        assert!(run.status.success() && log.contains(marker), "stage {n}, expected {marker}\n{log}");
        let image = fs::read(dir.join("out")).unwrap();
        let report = check(&history, &objects, &image).unwrap();
        assert_eq!((report.sections, report.fields, report.frames), if both { (11, 10, 4) } else { (7, 6, 3) });
        let current = Stage { objects, image };
        if n > 0 {
            controls(&history, &current);
        }
        let result = Command::new(dir.join("out")).status().unwrap();
        let expected = 2 * b + 3 + if both { 2 * a + 3 } else { 0 };
        assert_eq!(result.code(), Some(expected as i32));
        history.push(current);
    }

    verify_reports(dir, &history);
    // Prove the history itself was checked, including the first image
    // whose former data appears in every later image.
    let last = history.pop().unwrap();
    let at = file_offset(&parse(&history[0].image).unwrap(), b"wa");
    history[0].image[at] ^= 1;
    let answer = check(&history, &last.objects, &last.image);
    assert!(
        matches!(&answer,Err(Error::Contradiction(s)) if s.contains("history stage 0") && s.contains("unrelocated byte")),
        "{answer:?}"
    );
}

fn verify_reports(dir: &Path, stages: &[Stage]) {
    let mut rows = Vec::new();
    for (n, stage) in stages.iter().enumerate() {
        let mut paths = vec![format!("{n}\timage")];
        fs::write(dir.join(&paths[0]), &stage.image).unwrap();
        for (name, bytes) in NAMES.iter().zip(&stage.objects) {
            let path = format!("{n}-{name}");
            fs::write(dir.join(&path), bytes).unwrap();
            paths.push(path);
        }
        rows.push(paths);
    }
    let (last, prior) = rows.split_last().unwrap();
    fs::write(dir.join("prior.json"), serde_json::to_vec(prior).unwrap()).unwrap();
    let report = |code| {
        let run = Command::new(env!("CARGO_BIN_EXE_bald-validate"))
            .current_dir(dir)
            .args(["--json", "--gc-sections", "--replaced", "--history", "prior.json"])
            .args(last)
            .output()
            .unwrap();
        let r: serde_json::Value = serde_json::from_slice(&run.stdout).unwrap();
        assert_eq!(run.status.code(), Some(code), "{r}");
        r
    };
    let all = report(0);
    assert_eq!(all["verified_links"], stages.len());
    assert!(all["failed_stage"].is_null());
    let checked = all["stages"].as_array().unwrap();
    for (stage, record) in stages.iter().zip(checked) {
        let elf = parse(&stage.image).unwrap();
        let rows = record["extensions"].as_array().unwrap();
        for s in elf.sections.iter().filter(|s| matches!(s.name, b".bald.data" | b".bald.text" | b".bald.rodata")) {
            let mut end = s.addr;
            for row in rows.iter().filter(|row| row["section"].as_str().unwrap().as_bytes() == s.name) {
                assert_eq!(row["vaddr"], end);
                end += row["bytes"].as_u64().unwrap();
            }
            assert_eq!(end, s.addr + s.size);
        }
    }
    assert!(checked[2]["extensions"].as_array().unwrap().iter().any(|r| r["kind"] == "retired"));
    for (name, total) in all["verified_totals"].as_object().unwrap() {
        assert_eq!(checked.iter().map(|item| item[name].as_u64().unwrap()).sum::<u64>(), *total);
    }
    for i in [0, stages.len() / 2, stages.len() - 1] {
        let path = dir.join(&rows[i][0]);
        fs::write(&path, b"truncated").unwrap();
        let r = report(1);
        assert_eq!(r["failed_stage"], i + 1);
        assert_eq!(r["verified_links"], i);
        assert_eq!(&r["stages"].as_array().unwrap()[..], &checked[..i]);
        fs::remove_file(&path).unwrap();
        let r = report(3);
        assert_eq!(r["failed_stage"], i + 1);
        assert_eq!(r["verified_links"], i);
        fs::write(path, &stages[i].image).unwrap();
    }
}
