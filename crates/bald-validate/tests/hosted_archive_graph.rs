#![cfg(all(target_os = "linux", target_arch = "x86_64", target_env = "gnu", not(kani)))]
#![forbid(unsafe_code)]
mod hosted;
use bald_validate::{Error, validate_invocation};
use bald_validate_capture::{Replay, replay};
use std::fs;
use std::path::Path;
use std::process::Command;

fn run(dir: &Path, tool: &str, args: &[&str]) {
    let out = Command::new(tool).current_dir(dir).args(args).output().unwrap();
    assert!(out.status.success(), "{tool} {args:?} {out:?}");
}

#[test]
#[ignore = "requires GCC, GNU ar, glibc, Bald and link_snapshot"]
fn change_winner_across_archive_rebuilds() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    // Use a versioned protected symbol from the last provider.
    fs::write(dir.join("dep.c"), r#"__attribute__((visibility("protected"))) int bonus(void){return 5;}"#).unwrap();
    fs::write(dir.join("dep.map"), "DEMO_1 { global: bonus; };").unwrap();
    run(
        dir,
        "gcc",
        &["-O2", "-fPIC", "-shared", "-Wl,--version-script=dep.map,-soname,libdemo.so", "dep.c", "-o", "libdemo.so"],
    );
    fs::write(
        dir.join("main.c"),
        r#"
#include <stdio.h>
extern int first(void), probe(void);
extern int pick(void) __attribute__((visibility("hidden")));
int marker;
int (*volatile slot)(void) = pick;
int main(void){printf("%d %d %d %d\n",probe(),slot(),first(),marker);}
"#,
    )
    .unwrap();
    fs::write(
        dir.join("probe.s"),
        r#"
.globl probe
.type probe,@function
.hidden pick
probe: push %rcx
call pick
pop %rcx
ret
.size probe,.-probe
.section .note.GNU-stack,"",@progbits
"#,
    )
    .unwrap();
    fs::write(
        dir.join("weak.c"),
        r#"
extern int helper(void);
int first(void){return helper()+16;}
extern __typeof__(first) pick __attribute__((weak,alias("first"),visibility("hidden")));
"#,
    )
    .unwrap();

    fs::write(
        dir.join("strong.c"),
        r#"
int second(void){return 43;}
extern __typeof__(second) pick __attribute__((alias("second"),visibility("hidden")));
"#,
    )
    .unwrap();
    fs::write(dir.join("other.c"), "int unused(void){return 11;}").unwrap();
    fs::write(dir.join("marker.c"), "int marker=9;").unwrap();
    run(
        dir,
        "gcc",
        &["-fcommon", "-fPIE", "-O2", "-c", "main.c", "probe.s", "weak.c", "strong.c", "other.c", "marker.c"],
    );
    let store = tempfile::tempdir().unwrap();
    let mut captures = Vec::new();
    let mut gcc = hosted::compiler(dir, "gcc", "bfd");
    gcc.args([
        "-B",
        "shim/",
        "-fno-use-linker-plugin",
        "-fuse-ld=bfd",
        "-pie",
        "-Wl,--incremental,--stats,--no-fork,--build-id=0x1234abcd",
        "main.o",
        "probe.o",
        "-Wl,--start-group",
        "early.a",
        "pair.a",
        "-Wl,--end-group",
        "./libdemo.so",
        "-o",
        "app",
    ]);
    let steps: &[&[&str]] = &[
        &["weak.o", "other.o"],
        &["strong.o", "weak.o", "other.o"],
        &["other.o", "renamed.o", "weak.o"],
        &["other.o", "weak.o"],
    ];
    for (i, members) in steps.iter().enumerate() {
        if i != 0 {
            fs::remove_file(dir.join("pair.a")).unwrap();
            fs::remove_file(dir.join("early.a")).unwrap();
        }
        // The back edge from first() pulls helper on a group rescan.
        // Change the thin index and the size of the referenced object.
        let padding = ["int datum=1;", "int growth[128]={1};", "int datum=2;", "int value=2;"][i];
        fs::write(
            dir.join("helper.c"),
            format!("extern int bonus(void); int helper(void){{return bonus();}} {padding}"),
        )
        .unwrap();
        run(dir, "gcc", &["-fPIE", "-O2", "-c", "helper.c"]);
        run(dir, "ar", &["crsDT", "early.a", "helper.o", "marker.o"]);
        if i == 2 {
            fs::rename(dir.join("strong.o"), dir.join("renamed.o")).unwrap();
        }
        let mut args = vec!["crsD", "pair.a"];
        args.extend_from_slice(members);
        run(dir, "ar", &args);
        let out = gcc.output().unwrap();
        let log = String::from_utf8_lossy(&out.stderr);
        assert!(out.status.success() && log.contains("startup:"), "{log}");
        if i != 0 {
            assert!(log.contains("replace-declined:"), "{log}");
        }
        let pin = fs::read_to_string(dir.join("pin")).unwrap();
        let bundle = store.path().join(i.to_string());
        fs::rename(dir.join("frozen"), &bundle).unwrap();
        captures.push((bundle, pin, fs::read(dir.join("app")).unwrap()));
        let strong = matches!(i, 1 | 2);
        let out = Command::new(dir.join("app")).env_clear().env("LD_LIBRARY_PATH", dir).output().unwrap();
        assert!(out.status.success(), "{out:?}");
        assert_eq!(out.stdout, if strong { b"43 43 21 9\n" } else { b"21 21 21 9\n" });
    }
    run(dir, "ar", &["crsDT", "without.a", "helper.o"]);
    let without = fs::read(dir.join("without.a")).unwrap();
    tmp.close().unwrap();
    let mut history: Vec<bald_validate_invocation::Input> = Vec::new();
    for (step, ((bundle, pin, image), members)) in captures.into_iter().zip(steps).enumerate() {
        let mut saved = replay(&bundle, pin.trim()).unwrap();
        assert!(!saved.invocation.cwd.exists());
        assert_eq!(saved.image, image);
        validate_invocation(&saved.invocation, &saved.image).unwrap();
        let selected = bald_validate_invocation::select_dynamic(&saved.invocation).unwrap();
        let actual: Vec<_> = selected
            .owners
            .iter()
            .filter(|o| o.path.ends_with("pair.a"))
            .map(|o| o.member.as_ref().unwrap().clone())
            .collect();
        let expected: Vec<_> = members
            .iter()
            .enumerate()
            .filter(|(_, m)| **m != "other.o")
            .map(|(i, m)| (i, m.as_bytes().to_vec(), false))
            .collect();
        assert_eq!(actual, expected);
        check(&saved, matches!(step, 1 | 2));
        let pos = saved.invocation.inputs.iter().position(|x| x.path.ends_with("early.a")).unwrap();
        let current = saved.invocation.inputs[pos].clone();
        if let Some(old) = history.last() {
            let mut mixed = saved.invocation.clone();
            mixed.inputs[pos].thin[0] = old.thin[0].clone();
            let err = validate_invocation(&mixed, &saved.image).unwrap_err();
            assert_ne!(old.bytes, current.bytes);
            assert_eq!(
                old.thin[0].len().cmp(&current.thin[0].len()),
                [std::cmp::Ordering::Less, std::cmp::Ordering::Greater, std::cmp::Ordering::Equal][step - 1]
            );
            let why = if step == 3 { "archive index mismatch" } else { "size mismatch" };
            assert!(matches!(&err,Error::Unsupported(s) if s.contains(why)), "{err:?}");
        }
        if step == 2 {
            // Identical name, index and size. Only the contributed bytes changed.
            assert_eq!(history[0].bytes, current.bytes);
            saved.invocation.inputs[pos].thin[0] = history[0].thin[0].clone();
            let err = validate_invocation(&saved.invocation, &saved.image).unwrap_err();
            assert!(matches!(&err,Error::Contradiction(s) if s.contains("unrelocated byte")), "{err:?}");
        }
        if step == 3 {
            // Without the strong marker, the tentative definition would
            // need a COMMON slot, unsupported in this reserved layout.
            saved.invocation.inputs[pos].bytes = without.clone().into();
            saved.invocation.inputs[pos].thin.truncate(1);
            let err = validate_invocation(&saved.invocation, &saved.image).unwrap_err();
            assert!(matches!(&err,Error::Unsupported(s) if s.contains("COMMON")), "{err:?}");
        }
        history.push(current);
    }
}

fn check(saved: &Replay, strong: bool) {
    let image = &saved.image;
    let elf = bald_validate_elf::parse_pie(image).unwrap();
    let addr = |name: &[u8]| elf.symbols.iter().find(|s| s.name == name).unwrap().value;
    let section = |name: &[u8]| elf.sections.iter().find(|s| s.name == name).unwrap();
    let file_offset = |name: &[u8], at: u64| {
        let s = section(name);
        (s.offset + at - s.addr) as usize
    };
    let winner = if strong { addr(b"second") } else { addr(b"first") };
    assert_eq!(addr(b"pick"), winner);
    let call = addr(b"probe") + 1;
    let site = file_offset(b".text", call);
    assert_eq!(image[site], 0xe8);
    let rel = |target: u64| i32::try_from(i128::from(target) - i128::from(call) - 5).unwrap().to_le_bytes();
    assert_eq!(image[site + 1..site + 5], rel(winner));
    let slot = addr(b"slot");
    let ptr = file_offset(b".data", slot);
    let table = section(b".rela.dyn");
    let row = table.data.as_chunks::<24>().0.iter().position(|r| r[..8] == slot.to_le_bytes()).unwrap();
    let addend = table.offset as usize + row * 24 + 16;
    assert_eq!(image[addend - 8..addend], 8u64.to_le_bytes());
    assert_eq!(image[addend..addend + 8], winner.to_le_bytes());
    assert_eq!(image[ptr..ptr + 8], winner.to_le_bytes());
    if strong {
        let old = addr(b"first");
        for direct in [true, false] {
            let mut wrong = image.clone();
            if direct {
                wrong[site + 1..site + 5].copy_from_slice(&rel(old));
            } else {
                wrong[addend..addend + 8].copy_from_slice(&old.to_le_bytes());
                wrong[ptr..ptr + 8].copy_from_slice(&old.to_le_bytes());
            }
            let err = validate_invocation(&saved.invocation, &wrong).unwrap_err();
            assert!(matches!(&err,Error::Contradiction(s) if s.contains("expected target")), "{err:?}");
        }
    }
}

#[test]
#[ignore = "requires GCC, GNU ar, glibc, Bald and link_snapshot"]
fn hosted_common_coalesces_size_and_alignment_after_bss() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    fs::write(dir.join("other.c"), "long marker[1] __attribute__((aligned(64)));").unwrap();
    run(dir, "gcc", &["-fcommon", "-O2", "-fPIE", "-c", "other.c"]);
    let saved = hosted::capture(
        dir,
        "gcc",
        "bfd",
        r#"
#include <stdio.h>
long marker[4];
long *volatile slot = marker + 2;
int main(void) { marker[2] = 42; printf("%ld %ld\n", *slot, marker[3]); }
"#,
        &["-fcommon", "-fPIE", "-pie", "other.o", "-Wl,--build-id=0x1234abcd"],
    );
    validate_invocation(&saved.invocation, &saved.image).unwrap();
    assert_eq!(Command::new(dir.join("app")).output().unwrap().stdout, b"42 0\n");
    let elf = bald_validate_elf::parse_pie(&saved.image).unwrap();
    let index = elf.symbols.iter().position(|s| s.name == b"marker").unwrap();
    let marker = elf.symbols[index];
    let bss = elf.sections[marker.section];
    assert_eq!((marker.value - bss.addr, marker.size, bss.align), (64, 32, 64));
    let table = elf.sections.iter().find(|s| s.name == b".symtab").unwrap();
    let at = table.offset as usize + 24 * index;
    for (field, value, reason) in [(16, 8, "wrong COMMON"), (8, bss.addr, "overlapping COMMON")] {
        let mut changed = saved.image.clone();
        changed[at + field..at + field + 8].copy_from_slice(&value.to_le_bytes());
        let err = validate_invocation(&saved.invocation, &changed).unwrap_err();
        assert!(matches!(&err, Error::Contradiction(s) if s.contains(reason)), "{err}");
    }
}

#[test]
#[ignore = "requires GCC, glibc, Bald and link_snapshot"]
fn copy_storage_respects_ordinary_and_common_alignment() {
    for flags in [["-fPIE", "-pie"], ["-fno-pie", "-no-pie"]] {
        let saved = hosted::link(
            "gcc",
            "bfd",
            r#"
#include <stdio.h>
#include <unistd.h>
long marker[4] __attribute__((aligned(64)));
long *volatile slot = marker + 2;
int main(void) { marker[2] = 42; printf("%ld %d\n", *slot, optind); }
"#,
            &["-fcommon", flags[0], flags[1], "-Wl,--build-id=0x1234abcd"],
            b"42 1\n",
        );
        validate_invocation(&saved.invocation, &saved.image).unwrap();
        let elf = if saved.invocation.pie {
            bald_validate_elf::parse_pie(&saved.image)
        } else {
            bald_validate_elf::parse_dynamic_exec(&saved.image)
        }
        .unwrap();
        let symtab = elf.sections.iter().find(|s| s.name == b".symtab").unwrap();
        let row = elf.symbols.iter().position(|s| s.name == b"marker").unwrap();
        let marker = elf.symbols[row];
        let bss = elf.sections[marker.section];
        assert_eq!(marker.value - bss.addr, 128);
        let at = symtab.offset as usize + row * 24 + 8;
        for offset in [0, 64, 127] {
            let mut bad = saved.image.clone();
            bad[at..at + 8].copy_from_slice(&(bss.addr + offset).to_le_bytes());
            let err = validate_invocation(&saved.invocation, &bad).unwrap_err();
            assert!(matches!(&err, Error::Contradiction(s) if s.contains("COMMON")), "{err}");
        }
    }
}

#[test]
#[ignore = "requires GNU as, ar, ld and Bald"]
fn selected_archive_and_needed_libraries_are_independent_across_reorders() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    for (name, body) in [
        ("hello", "call dep@PLT; ret"),
        ("dep", "mov $12,%eax; ret"),
        ("worker", "mov $34,%eax; ret"),
        ("_start", "call hello@PLT; call worker; ret"),
    ] {
        let source = format!(
            ".globl {name}\n.type {name},@function\n{name}: {body}\n.size {name},.-{name}\n.section .note.GNU-stack,\"\",@progbits\n"
        );
        fs::write(dir.join("input.s"), source).unwrap();
        run(dir, "as", &["-o", &format!("{name}.o"), "input.s"]);
    }
    run(dir, "ar", &["crs", "workers.a", "worker.o"]);
    run(dir, "ld.bfd", &["-shared", "--hash-style=both", "-soname", "libdep.so", "-o", "libdep.so", "dep.o"]);
    run(
        dir,
        "ld.bfd",
        &["-shared", "--hash-style=both", "-soname", "libhello.so", "-o", "libhello.so", "hello.o", "libdep.so"],
    );
    for driver in ["ld.bfd", "ld.lld"] {
        let check = |order: &str| {
            let (snapshot, image) = pie(dir, driver, order);
            let coverage = validate_invocation(&snapshot, &image).unwrap();
            assert_eq!((coverage.sections, coverage.fields, coverage.dynamic_fields), (2, 2, 1));
            (snapshot, image)
        };
        let (first, both) = check("libhello.so _start.o workers.a libdep.so");
        let (second, one) = check("_start.o --as-needed libhello.so --start-group workers.a --end-group libdep.so");
        for (cmd, wrong) in [(&first, &one), (&second, &both)] {
            let error = validate_invocation(cmd, wrong).unwrap_err();
            assert!(matches!(&error, Error::Contradiction(_)), "{error}");
        }
        let (reverse, _) = check("libdep.so libhello.so _start.o workers.a");
        assert!(matches!(validate_invocation(&reverse, &both), Err(Error::Contradiction(_))));
    }
}

fn pie(dir: &Path, driver: &str, order: &str) -> (bald_validate_invocation::Invocation, Vec<u8>) {
    use std::os::unix::process::CommandExt;
    let linker = fs::canonicalize(std::env::var_os("BALD_INTERNAL_TEST_GC_LINKER").unwrap()).unwrap();
    let mut args = vec![
        "--no-incremental",
        "--no-fork",
        "--hash-style=both",
        "-pie",
        "-e",
        "_start",
        "--dynamic-linker=/lib64/ld-linux-x86-64.so.2",
        "-o",
        "pie",
    ];
    args.extend(order.split_whitespace());
    let cmd: Vec<_> = std::iter::once(driver).chain(args.iter().copied()).map(Into::into).collect();
    let snapshot = bald_validate_invocation::capture(dir, &cmd).unwrap();
    let result = Command::new(&linker).arg0(driver).current_dir(dir).args(args).output().unwrap();
    assert!(result.status.success(), "{result:?}");
    let image = fs::read(dir.join("pie")).unwrap();
    (snapshot, image)
}

#[test]
#[ignore = "requires GNU as, ar, ld and Bald"]
fn earlier_dso_only_prevents_pulls_for_the_name_it_provides() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    for (name, body) in [
        ("worker", "mov $34,%eax; ret"),
        ("extra", "mov $56,%eax; ret"),
        ("anchor", "ret"),
        ("_start", "call worker@PLT; call extra; call anchor@PLT; ret"),
    ] {
        fs::write(dir.join("input.s"), format!(
            ".globl {name}\n.type {name},@function\n{name}: {body}\n.size {name},.-{name}\n.section .note.GNU-stack,\"\",@progbits\n"
        )).unwrap();
        run(dir, "as", &["-o", &format!("{name}.o"), "input.s"]);
    }
    run(
        dir,
        "ld.bfd",
        &["-shared", "--hash-style=both", "-soname", "libw.so", "-o", "libw.so", "worker.o", "anchor.o"],
    );
    run(dir, "ld.bfd", &["-r", "-o", "both.o", "worker.o", "extra.o"]);
    run(dir, "ar", &["crs", "both.a", "both.o"]);
    run(dir, "ar", &["crsT", "split.a", "worker.o", "extra.o"]);
    for driver in ["ld.bfd", "ld.lld"] {
        let check = |order: &str, names: &[&str], dynamic| {
            let (cmd, image) = pie(dir, driver, order);
            let selected = bald_validate_invocation::select_dynamic(&cmd).unwrap();
            let members: Vec<_> = selected
                .owners
                .iter()
                .filter_map(|o| o.member.as_ref().map(|m| std::str::from_utf8(&m.1).unwrap()))
                .collect();
            assert_eq!(members, names);
            let coverage = validate_invocation(&cmd, &image).unwrap();
            assert_eq!(coverage.dynamic_fields, dynamic);
            (cmd, image)
        };
        let (late, imported) = check("_start.o libw.so split.a", &["extra.o"], 2);
        check("libw.so _start.o split.a", &["extra.o"], 2);
        check("libw.so _start.o worker.o split.a", &["extra.o"], 1);
        let (early, local) = check("_start.o split.a libw.so", &["worker.o", "extra.o"], 1);
        let (second, combined) = check("libw.so _start.o both.a", &["both.o"], 1);
        // The dependency still exports worker. Check the regular
        // winner's published address even though its caller is local.
        let elf = bald_validate_elf::parse_pie(&combined).unwrap();
        let table = elf.sections.iter().find(|s| s.name == b".dynsym").unwrap();
        let strings = elf.sections[table.link].data;
        let row = table
            .data
            .as_chunks::<24>()
            .0
            .iter()
            .position(|s| {
                let offset = u32::from_le_bytes(s[..4].try_into().unwrap());
                bald_validate_elf::dynamic::string(strings, offset).unwrap() == b"worker"
            })
            .unwrap();
        let mut bad = combined.clone();
        bad[table.offset as usize + row * 24 + 8] ^= 1;
        assert!(matches!(validate_invocation(&second, &bad), Err(Error::Contradiction(_))));
        for (cmd, wrong) in [(&late, &local), (&early, &imported), (&second, &imported), (&late, &combined)] {
            let err = validate_invocation(cmd, wrong).unwrap_err();
            assert!(matches!(err, Error::Contradiction(_)), "{err}");
        }
    }
}
