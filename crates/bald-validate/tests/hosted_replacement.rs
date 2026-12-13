//! Whole-section SHF_MERGE copies in replacement images. Only unmodified
//! linker outputs are executed.
#![cfg(all(target_arch = "x86_64", target_os = "linux", not(kani)))]
#![forbid(unsafe_code)]

use bald_validate::{Error, validate_invocation};
use bald_validate_capture::{Replay, replay};
use bald_validate_elf::parse_pie;
use std::env;
use std::fs;
use std::os::unix::fs::{PermissionsExt, symlink};
use std::path::Path;
use std::process::Command;

fn assemble(dir: &Path, name: &str, source: &str) {
    let source = format!("{source}\n.section .note.GNU-stack,\"\",@progbits\n");
    fs::write(dir.join("input.s"), source).unwrap();
    let status = Command::new("as").current_dir(dir).args(["--64", "-o", name, "input.s"]).status().unwrap();
    assert!(status.success());
}

fn getter(dir: &Path, first: bool, edited: bool, byte_delta: u8) {
    // Change the immediate and label spelling independently of string bytes.
    let (obj, function, tail, byte) = if first {
        ("x.o", "getx", "movl %eax,%edi; jmp gety", 20)
    } else {
        ("y.o", "gety", "addl %edi,%eax; ret", 10)
    };
    let byte = byte + byte_delta;
    let label = if edited { "other" } else { "value" };
    let add = if edited { 7 } else { 6 };
    let source = format!(
        r#"
        .section .text.{function},"ax",@progbits
        .globl {function}
        .type {function},@function
    {function}:
        .cfi_startproc
        movzbl .L{label}(%rip),%eax
        addl ${add},%eax
        {tail}
        .cfi_endproc
        .size {function},.-{function}

        .section .rodata.str1.1,"aMS",@progbits,1
    .L{label}:
        .byte {byte},0
    "#
    );
    assemble(dir, obj, &source);
}

fn link(dir: &Path, edits: u8) -> Replay {
    let bundle = dir.join(format!("snapshot-{edits}"));
    let linked = Command::new("gcc")
        .current_dir(dir)
        .env("SNAPSHOT", fs::canonicalize(env::var_os("BALD_INTERNAL_TEST_SNAPSHOT").unwrap()).unwrap())
        .env("DRIVER", dir.join("ld.bfd"))
        .env("DEST", &bundle)
        .args(["-B", "shim/", "-fno-use-linker-plugin", "-fuse-ld=bfd", "-pie"])
        .arg("-Wl,--eh-frame-hdr,--build-id=0x1234abcd,--incremental,--no-fork,--stats,--gc-sections")
        .args(["-Wl,-z,relro,-z,now,--strip-debug", "-o", "app", "main.o", "x.o", "y.o"])
        .output()
        .unwrap();
    let log = String::from_utf8_lossy(&linked.stderr);
    let route = if edits == 0 { "startup:" } else { "replace-link:" };
    assert!(linked.status.success() && log.contains(route), "{log}");
    let pin = fs::read_to_string(dir.join("pin")).unwrap();
    let saved = replay(&bundle, pin.trim()).unwrap();
    assert_eq!(saved.image, fs::read(dir.join("app")).unwrap());
    assert_eq!(Command::new(dir.join("app")).status().unwrap().code(), Some(42 + i32::from(edits)));
    saved
}

fn controls(saved: &Replay, previous: &[u8], edits: usize) {
    let raw = &saved.image;
    let elf = parse_pie(raw).unwrap();
    let section = |name: &[u8]| elf.sections.iter().find(|s| s.name == name).unwrap();
    assert!(section(b".note.gnu.build-id").data.ends_with(&[0x12, 0x34, 0xab, 0xcd]));
    let pool = section(b".rodata");
    let moved = section(b".bald.rodata");
    assert_eq!(pool.data, [20, 0, 10, 0]);
    assert_eq!(moved.data, &pool.data[..2 * edits]);
    assert_eq!((section(b".bald.text").size, section(b".bald.data").size), (0, 0));

    let reject = |bytes: &[u8], what: &str| {
        let result = validate_invocation(&saved.invocation, bytes);
        assert!(matches!(result, Err(Error::Contradiction(_))), "{what}: {result:?}");
    };
    let change = |at: u64, what: &str| {
        let mut bad = raw.clone();
        bad[at as usize] ^= 1;
        reject(&bad, what);
    };
    reject(previous, "stale image");
    let marker = elf.symbols.iter().position(|s| s.name == b"__FRAME_END__").unwrap();
    let at = section(b".symtab").offset as usize + marker * 24 + 8;
    let frames = section(b".eh_frame");
    let end = frames.addr + frames.size - 4;
    assert!(elf.symbols[marker].value < end);
    let mut bad = raw.clone();
    bad[at..at + 8].copy_from_slice(&end.to_le_bytes());
    reject(&bad, "repointed retained CRT frame marker");
    for name in [b".bald.text".as_slice(), b".bald.rodata", b".bald.data", b".eh_frame", b".eh_frame_hdr", b".rela.dyn"]
    {
        let s = section(name);
        change(s.offset + s.size, "nonzero spare");
    }
    let segment = elf.segments.iter().position(|p| p.kind == 1 && p.vaddr == moved.addr).unwrap();
    change(elf.phoff + segment as u64 * 56 + 4, "executable constants");
    change(elf.phoff + segment as u64 * 56 + 32, "wrong file extent");

    for (i, getter) in [b"getx", b"gety"].into_iter().take(edits).enumerate() {
        let delta = 2 * i as u64;
        let mut wrong = raw.clone();
        wrong[(moved.offset + delta) as usize] = pool.data[(delta ^ 2) as usize];
        reject(&wrong, "wrong live string");
        let target = moved.addr + delta;

        let function = elf.symbols.iter().find(|s| s.name == getter).unwrap();
        let text = elf.sections[function.section];
        let start = text.offset + function.value - text.addr;
        change(start + 9, "stale immediate");

        // A plausible PC-relative field can still point at the wrong
        // live atom. Also try the old pool's exact duplicate.
        let at = (start + 3) as usize;
        let disp = i32::from_le_bytes(raw[at..at + 4].try_into().unwrap());
        assert_eq!((function.value + 7).checked_add_signed(i64::from(disp)), Some(target));
        for wrong in [pool.addr + delta, pool.addr + (delta ^ 2)] {
            let mut bad = raw.clone();
            let offset = i32::try_from(i128::from(wrong) - i128::from(function.value + 7)).unwrap();
            bad[at..at + 4].copy_from_slice(&offset.to_le_bytes());
            reject(&bad, "redirected constant");
        }
    }
}

fn setup() -> tempfile::TempDir {
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    symlink(fs::canonicalize(env::var_os("BALD_INTERNAL_TEST_GC_LINKER").unwrap()).unwrap(), dir.join("ld.bfd"))
        .unwrap();
    fs::create_dir(dir.join("shim")).unwrap();
    let shim = dir.join("shim/ld.bfd");
    fs::write(&shim, "#!/bin/sh\nexec \"$SNAPSHOT\" run \"$DEST\" \"$DRIVER\" \"$@\" >pin\n").unwrap();
    fs::set_permissions(shim, fs::Permissions::from_mode(0o755)).unwrap();
    assemble(
        dir,
        "main.o",
        r#"
        .section .text.main,"ax",@progbits
        .globl main
        .type main,@function
    main:
        .cfi_startproc
        leaq marker(%rip),%rdx
        jmp getx
        .cfi_endproc
        .size main,.-main
        .section .gcc_except_table,"a",@progbits
        .p2align 2
    marker:
        .long 0
    "#,
    );
    getter(dir, true, false, 0);
    getter(dir, false, false, 0);
    temp
}

#[test]
#[ignore = "requires GCC, glibc, Bald and the link_snapshot example"]
fn hosted_replacement_keeps_the_edited_objects_and_unwind_records_consistent() {
    let temp = setup();
    let dir = temp.path();
    let mut previous = Vec::new();
    for edits in 0..=2 {
        if edits != 0 {
            getter(dir, edits == 1, true, 0);
        }
        let saved = link(dir, edits);
        let checked = validate_invocation(&saved.invocation, &saved.image).unwrap();
        assert!(checked.frames > 0 && checked.fields > 0 && checked.dynamic_fields > 0);
        if edits != 0 {
            controls(&saved, &previous, usize::from(edits));
        }
        previous = saved.image;
    }
}

#[test]
#[ignore = "requires GCC, glibc, Bald and the link_snapshot example"]
fn changing_only_a_local_merged_string_needs_the_verified_initial_pool() {
    let temp = setup();
    let dir = temp.path();
    let initial = link(dir, 0);
    let baseline = validate_invocation(&initial.invocation, &initial.image).unwrap();

    // Keep the local .Lvalue label, instructions, and references identical.
    // Even the object file must differ in exactly this one string byte.
    let mut before = fs::read(dir.join("x.o")).unwrap();
    let obj = bald_validate_elf::parse(&before).unwrap();
    let strings = obj.sections.iter().find(|s| s.name == b".rodata.str1.1").unwrap();
    assert_eq!(strings.data, [20, 0]);
    let at = strings.offset as usize;
    before[at] = 21;
    getter(dir, true, false, 1);
    assert_eq!(fs::read(dir.join("x.o")).unwrap(), before);

    let mut edit = link(dir, 1);
    let elf = parse_pie(&edit.image).unwrap();
    let section = |name: &[u8]| elf.sections.iter().find(|s| s.name == name).unwrap();
    let old = section(b".rodata");
    let new = section(b".bald.rodata");
    assert_eq!(old.data, [20, 0, 10, 0]);
    assert_eq!(new.data, [21, 0]);
    // The superseded string has no justification in the new inputs.
    assert!(validate_invocation(&edit.invocation, &edit.image).is_err());
    let function = elf.symbols.iter().find(|s| s.name == b"getx").unwrap();
    let text = elf.sections[function.section];
    let place = (text.offset + function.value - text.addr + 3) as usize;
    let stale = i32::try_from(i128::from(old.addr) - i128::from(function.value + 7)).unwrap();
    let changed = [old.offset as usize, new.offset as usize];
    assert_eq!(bald_validate::validate_after(&initial, &edit).unwrap(), baseline);
    for at in changed {
        edit.image[at] ^= 1;
        assert!(bald_validate::validate_after(&initial, &edit).is_err());
        edit.image[at] ^= 1;
    }
    edit.image[place..place + 4].copy_from_slice(&stale.to_le_bytes());
    assert!(bald_validate::validate_after(&initial, &edit).is_err());
}
