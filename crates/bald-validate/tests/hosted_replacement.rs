//! Whole-section SHF_MERGE copies in replacement images. Only unmodified
//! linker outputs are executed.
#![cfg(all(target_arch = "x86_64", target_os = "linux", not(kani)))]
#![forbid(unsafe_code)]

use bald_validate::{Error, validate_invocation};
use bald_validate_capture::{Replay, replay};
use bald_validate_elf::{Elf, parse_pie};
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

fn link(dir: &Path, edits: u8, status: i32) -> Replay {
    link_objects(dir, edits, status, &["-Wl,--gc-sections", "x.o", "y.o"])
}

fn link_objects(dir: &Path, edits: u8, status: i32, inputs: &[&str]) -> Replay {
    let bundle = dir.join(format!("snapshot-{edits}"));
    let linked = Command::new("gcc")
        .current_dir(dir)
        .env("SNAPSHOT", fs::canonicalize(env::var_os("BALD_INTERNAL_TEST_SNAPSHOT").unwrap()).unwrap())
        .env("DRIVER", dir.join("ld.bfd"))
        .env("DEST", &bundle)
        .args(["-B", "shim/", "-fno-use-linker-plugin", "-fuse-ld=bfd", "-pie"])
        .arg("-Wl,--eh-frame-hdr,--build-id=0x1234abcd,--incremental,--no-fork,--stats")
        .args(["-Wl,-z,relro,-z,now,--strip-debug", "-o", "app", "main.o"])
        .args(inputs)
        .output()
        .unwrap();
    let log = String::from_utf8_lossy(&linked.stderr);
    let route = if edits == 0 { "startup:" } else { "replace-link:" };
    assert!(linked.status.success() && log.contains(route), "{log}");
    let pin = fs::read_to_string(dir.join("pin")).unwrap();
    let saved = replay(&bundle, pin.trim()).unwrap();
    assert_eq!(saved.image, fs::read(dir.join("app")).unwrap());
    assert_eq!(Command::new(dir.join("app")).status().unwrap().code(), Some(status));
    saved
}

// The first instruction in each getter is movzbl disp32(%rip),%eax.
fn redirect(elf: &Elf<'_>, getter: &[u8], target: u64) -> (std::ops::Range<usize>, [u8; 4]) {
    let function = elf.symbols.iter().find(|s| s.name == getter).unwrap();
    let text = elf.sections[function.section];
    let place = (text.offset + function.value - text.addr + 3) as usize;
    let disp = i32::try_from(i128::from(target) - i128::from(function.value + 7)).unwrap();
    (place..place + 4, disp.to_le_bytes())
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

    if edits == 2 {
        // Both getters are live. Swapping either their distinct targets
        // or their payloads preserves the program's summed exit code, but
        // changes the identity of both references. Swapping both together
        // gives a second valid placement, with no change to the inputs.
        let mut wrong = raw.clone();
        let at = moved.offset as usize;
        wrong.swap(at, at + 2);
        reject(&wrong, "swapped extension bytes");
        let mut alternate = raw.clone();
        for (name, target) in [(b"getx", moved.addr + 2), (b"gety", moved.addr)] {
            let (field, bytes) = redirect(&elf, name, target);
            alternate[field].copy_from_slice(&bytes);
        }
        reject(&alternate, "swapped extension references");
        alternate.swap(at, at + 2);
        assert_eq!(
            validate_invocation(&saved.invocation, &alternate).unwrap(),
            validate_invocation(&saved.invocation, raw).unwrap()
        );
    }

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
    let temp = cache_tempdir();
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
        let saved = link(dir, edits, 42 + i32::from(edits));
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
    let initial = link(dir, 0, 42);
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

    let mut edit = link(dir, 1, 43);
    let elf = parse_pie(&edit.image).unwrap();
    let section = |name: &[u8]| elf.sections.iter().find(|s| s.name == name).unwrap();
    let old = section(b".rodata");
    let new = section(b".bald.rodata");
    assert_eq!(old.data, [20, 0, 10, 0]);
    assert_eq!(new.data, [21, 0]);
    // The superseded string has no justification in the new inputs.
    assert!(validate_invocation(&edit.invocation, &edit.image).is_err());
    let (x, stale) = redirect(&elf, b"getx", old.addr);
    let (y, divert) = redirect(&elf, b"gety", new.addr);
    let copy = new.offset as usize;
    let changed = [(old.offset as usize, "retained pool differs"), (new.offset as usize, "wrong copied merge bytes")];
    assert_eq!(bald_validate::validate_after(&initial, &edit).unwrap(), baseline);
    for (at, reason) in changed {
        edit.image[at] ^= 1;
        let result = bald_validate::validate_after(&initial, &edit);
        assert!(matches!(&result, Err(Error::Contradiction(s)) if s.contains(reason)), "{result:?}");
        edit.image[at] ^= 1;
    }
    edit.image[x].copy_from_slice(&stale);
    let result = bald_validate::validate_after(&initial, &edit);
    assert!(matches!(result,Err(Error::Contradiction(s)) if s.contains("wrong read-only extension anchor")));

    // Repurpose the entire extension as a plausible copy of y, with
    // both getter fields landing on matching *old* atoms. The changed x
    // no longer has a checked copy. Its stale pool byte cannot justify it.
    edit.image[copy] = 10;
    edit.image[y].copy_from_slice(&divert);
    let result = bald_validate::validate_after(&initial, &edit);
    assert!(matches!(&result, Err(Error::Contradiction(s)) if s.contains("retired atom lacks")), "{result:?}");
}

#[test]
#[ignore = "requires GCC, glibc, Bald and the link_snapshot example"]
fn only_one_of_two_duplicate_strings_has_a_reference_to_the_copy() {
    let temp = setup();
    let dir = temp.path();
    // Make both input strings identical. Only getx changes between links.
    getter(dir, false, false, 10);
    let initial = link(dir, 0, 52);
    let baseline = validate_invocation(&initial.invocation, &initial.image).unwrap();
    getter(dir, true, true, 0);
    let mut edit = link(dir, 1, 53);
    assert_eq!(validate_invocation(&edit.invocation, &edit.image).unwrap(), baseline);
    let elf = parse_pie(&edit.image).unwrap();
    let section = |name: &[u8]| elf.sections.iter().find(|s| s.name == name).unwrap();
    let old = section(b".rodata");
    let new = section(b".bald.rodata");
    assert_eq!(old.data, [20, 0]);
    assert_eq!(new.data, old.data);
    let (place, original) = redirect(&elf, b"gety", old.addr);
    let (_, changed) = redirect(&elf, b"gety", new.addr);
    assert_eq!(edit.image[place.clone()], original);
    // Both definitions would now claim the same extension. The loaded
    // byte remains unchanged, so checking just the runtime value misses it.
    edit.image[place].copy_from_slice(&changed);
    let result = validate_invocation(&edit.invocation, &edit.image);
    assert!(matches!(&result, Err(Error::Unsupported(s)) if s.contains("no unique read-only extension")), "{result:?}");
}

#[test]
#[ignore = "requires GCC, glibc, Bald and the link_snapshot example"]
fn copied_switch_preserves_unclaimed_retired_words() {
    check_switch(false);
    check_switch(true);
}

fn check_switch(mixed: bool) {
    let temp = setup();
    let dir = temp.path();
    let switch = |add| {
        let prefix = if mixed { ".fill 32,1,0x6d" } else { "" };
        let (before, after) = match (mixed, add) {
            (true, 6) => ("", "nop"),
            (true, 7) => ("nop", ""),
            _ => ("", ""),
        };
        let source = format!(
            r#"
        .section .text.getx,"ax",@progbits
        .globl getx
        .type getx,@function
    getx:
        .cfi_startproc
        leaq .Lswitch(%rip),%rdx
        movslq 4(%rdx),%rax
        addq %rdx,%rax
        jmp *%rax
        {before}
    .Lother:
        xorl %eax,%eax
        ret
        {after}
    .Ltake:
        movzbl .Lstr{add}(%rip),%eax
        addl ${add},%eax
        movl %eax,%edi
        jmp gety
        .cfi_endproc
        .size getx,.-getx
        .section .rodata.str1.1,"aMS",@progbits,1
    .Lstr{add}:
        .byte 20,0
        .section .rodata,"a",@progbits
        .p2align 2
        {prefix}
    .Lswitch:
        .long .Lother-.Lswitch
        .long .Ltake-.Lswitch
        .long .Lother-.Lswitch
    "#
        );
        assemble(dir, "x.o", &source);
    };
    switch(6);
    let initial = link(dir, 0, 42);
    let baseline = validate_invocation(&initial.invocation, &initial.image).unwrap();
    switch(7);
    let mut edit = link(dir, 1, 43);
    let elf = parse_pie(&edit.image).unwrap();
    let section = |name: &[u8]| elf.sections.iter().find(|s| s.name == name).unwrap();
    let old = section(b".rodata");
    let new = section(b".bald.rodata");
    assert!(baseline.extensions.is_empty());
    let mut baseline = baseline;
    baseline.extensions.push((new.addr, new.size));
    let cold = parse_pie(&initial.image).unwrap();
    let original = cold.sections.iter().find(|s| s.name == b".rodata").unwrap();
    if mixed {
        // The table begins 32 bytes into its input. Moving the first
        // case label by one changes two otherwise valid displacements,
        // without changing the size or address of getx.
        assert_eq!(new.size, 44);
        assert_eq!(&new.data[..32], &[0x6d; 32]);
        assert_eq!(&old.data[2..44], &original.data[2..44]);
        assert_eq!(bald_validate::validate_after(&initial, &edit).unwrap(), baseline);
        let at = old.offset as usize + 32;
        // A hypothetical cold table computed using the new case address
        // differs from the verified old image. Reject that substitution.
        for pos in [at, at + 8] {
            let word = i32::from_le_bytes(edit.image[pos..pos + 4].try_into().unwrap());
            edit.image[pos..pos + 4].copy_from_slice(&(word + 1).to_le_bytes());
        }
        let result = bald_validate::validate_after(&initial, &edit);
        assert!(
            matches!(&result,Err(Error::Contradiction(s)) if s.contains("unexplained retired read-only bytes")),
            "{result:?}"
        );
        return;
    }
    assert_eq!(new.size, 12);
    // The string overwrites half of the first word. The other ten
    // bytes retain the cold displacements, distinct from the live ones.
    assert_eq!(&old.data[..2], &[20, 0]);
    assert_eq!(&old.data[2..12], &original.data[2..12]);
    assert_ne!(&old.data[2..12], &new.data[2..]);
    assert_eq!(validate_invocation(&edit.invocation, &edit.image).unwrap(), baseline);
    let controls = [
        (old.offset + 2..old.offset + 12, "unexplained retired read-only bytes"),
        (new.offset..new.offset + 12, "relocation type 2"),
    ];
    for (range, reason) in controls {
        for at in range {
            edit.image[at as usize] ^= 1;
            let result = validate_invocation(&edit.invocation, &edit.image);
            assert!(matches!(&result, Err(Error::Contradiction(s)) if s.contains(reason)), "{at:#x}: {result:?}");
            edit.image[at as usize] ^= 1;
        }
    }
}

#[test]
#[ignore = "requires GCC, glibc, Bald and the link_snapshot example"]
fn extra_strings_shift_the_live_label_beyond_the_old_slot() {
    let temp = setup();
    let dir = temp.path();
    let initial = link(dir, 0, 42);
    let baseline = validate_invocation(&initial.invocation, &initial.image).unwrap();

    // The .Lvalue label moves to offset six in the changed input.
    // The old two-byte section cannot locate that reference.
    getter(dir, true, false, 1);
    let body = fs::read_to_string(dir.join("input.s")).unwrap();
    let grown = body.replace(".Lvalue:", ".asciz \"extra\"\n.Lvalue:");
    assemble(dir, "x.o", &grown);
    let mut edit = link(dir, 1, 43);
    let elf = parse_pie(&edit.image).unwrap();
    let copy = elf.sections.iter().find(|s| s.name == b".bald.rodata").unwrap();
    assert_eq!(copy.data, b"extra\0\x15\0");
    let (field, wrong) = redirect(&elf, b"getx", copy.addr);
    let checked = bald_validate::validate_after(&initial, &edit).unwrap();
    assert_eq!(checked.bytes, baseline.bytes + 6);
    assert_eq!(checked.sections, baseline.sections);
    edit.image[field].copy_from_slice(&wrong);
    let result = bald_validate::validate_after(&initial, &edit);
    assert!(
        matches!(&result,Err(Error::Contradiction(s)) if s.contains("wrong read-only extension anchor")),
        "{result:?}"
    );
}

#[test]
#[ignore = "requires GCC, glibc, Bald and the link_snapshot example"]
fn stale_plain_constant_in_a_read_only_extension_contradicts_its_input() {
    let temp = setup();
    let dir = temp.path();
    let constant = |data: &str| {
        getter(dir, true, false, 0);
        let source = fs::read_to_string(dir.join("input.s"))
            .unwrap()
            .replace(r#".rodata.str1.1,"aMS",@progbits,1"#, r#".rodata.value,"a",@progbits"#)
            .replace(".byte 20,0", data);
        assemble(dir, "x.o", &source);
    };
    constant(".byte 20,0");
    let initial = link(dir, 0, 42);
    // The first two bytes also match gety's complete, unrelated string.
    constant(".byte 10,0,23,24,25,26");
    let mut edit = link(dir, 1, 32);
    bald_validate::validate_after(&initial, &edit).unwrap();
    let elf = parse_pie(&edit.image).unwrap();
    let copy = elf.sections.iter().find(|s| s.name == b".bald.rodata").unwrap();
    assert_eq!(copy.data, [10, 0, 23, 24, 25, 26]);
    // Keep the reference intact. Even a byte the getter never reads
    // must agree with the input at the recovered location.
    let last = copy.offset as usize + 5;
    edit.image[last] ^= 1;
    let result = bald_validate::validate_after(&initial, &edit);
    assert!(matches!(&result, Err(Error::Contradiction(s)) if s.contains("unrelocated byte")), "{result:?}");
}

#[test]
#[ignore = "requires GCC, glibc, Bald and the link_snapshot example"]
fn reordered_archive_demands_keep_verified_initial_slots() {
    let temp = setup();
    let dir = temp.path();
    // y precedes x in the archive but is initially demanded by x alone.
    assert!(Command::new("ar").current_dir(dir).args(["rcs", "libxy.a", "y.o", "x.o"]).status().unwrap().success());
    let run = |target: &str, tag: u8, stage| {
        let source = format!(
            r#"
        .section .text.main,"ax",@progbits
        .globl main
        .type main,@function
    main:
        .cfi_startproc
        leaq {target}(%rip),%rdx
        movzbl .Ltag(%rip),%eax
        jmp getx
        .cfi_endproc
        .size main,.-main
        .section .rodata.str1.1,"aMS",@progbits,1
    .Ltag:
        .byte {tag},0
        "#
        );
        assemble(dir, "main.o", &source);
        link_objects(dir, stage, 42, &["libxy.a"])
    };
    let initial = run("getx", 40, 0);
    let baseline = validate_invocation(&initial.invocation, &initial.image).unwrap();
    let mut edit = run("gety", 41, 1);
    let order = |s: &Replay| {
        let inputs = bald_validate_invocation::select_dynamic(&s.invocation).unwrap();
        inputs
            .objects
            .iter()
            .flat_map(|b| {
                let obj = bald_validate_elf::parse(b).unwrap();
                obj.symbols
                    .into_iter()
                    .filter(|s| s.section != 0 && matches!(s.name, b"getx" | b"gety"))
                    .map(|s| s.name[3])
            })
            .collect::<Vec<_>>()
    };
    assert_eq!(order(&initial), b"xy");
    assert_eq!(order(&edit), b"yx");
    assert_eq!(bald_validate::validate_after(&initial, &edit).unwrap(), baseline);
    let elf = parse_pie(&edit.image).unwrap();
    let x = elf.symbols.iter().find(|s| s.name == b"getx").unwrap();
    // Slot order must not alter semantic identity. Point main's newly
    // introduced demand back at x, preserving all object and table bytes.
    let (field, wrong) = redirect(&elf, b"main", x.value);
    edit.image[field].copy_from_slice(&wrong);
    let result = bald_validate::validate_after(&initial, &edit);
    assert!(matches!(&result,Err(Error::Contradiction(s)) if s.contains("relocation type 2")), "{result:?}");

    // A changed definition set cannot inherit a different file's slot.
    let selected = bald_validate_invocation::select_dynamic(&edit.invocation).unwrap();
    let mut objects = selected.objects.iter().map(|bytes| bald_validate_elf::parse(bytes).unwrap()).collect::<Vec<_>>();
    let x = objects.iter_mut().flat_map(|obj| &mut obj.symbols).find(|s| s.name == b"getx" && s.section != 0).unwrap();
    x.name = b"other";
    let mut initial = bald_validate_slots::retain(&initial).unwrap();
    let result = initial.advance(&edit.invocation, |step| {
        bald_validate_slots::inputs(Some(step), &selected.objects, &objects, &Default::default()).map(drop)
    });
    assert!(matches!(result,Err(bald_validate_elf::ReadError::Unsupported(s)) if s.contains("definition set")));
}

#[test]
#[ignore = "requires GCC, glibc, Bald and the link_snapshot example"]
fn new_import_after_a_copy_moves_dynamic_tables_and_main() {
    let temp = setup();
    let dir = temp.path();
    let run = |stage: u8, message: &str, extra: &str| {
        let source = format!(
            r#"
        .section .text.main,"ax",@progbits
        .globl main
        .type main,@function
    main:
        .cfi_startproc
        pushq %rbx
        .cfi_adjust_cfa_offset 8
        .cfi_offset 3,-16
        movq stderr(%rip),%rbx
        {extra}
        leaq .Ltag(%rip),%rdi
        call strlen@PLT
        popq %rbx
        .cfi_adjust_cfa_offset -8
        .cfi_restore 3
        ret
        .cfi_endproc
        .size main,.-main
        .section .rodata.str1.1,"aMS",@progbits,1
    .Ltag:
        .asciz "{message}"
        "#
        );
        assemble(dir, "main.o", &source);
        link_objects(dir, stage, message.len() as i32, &[])
    };
    let initial = run(0, "hello", "");
    let baseline = validate_invocation(&initial.invocation, &initial.image).unwrap();
    let edit = run(1, "hello again", "leaq .Ltag(%rip),%rdi; call puts@PLT");
    let checked = bald_validate::validate_after(&initial, &edit).unwrap();
    assert_eq!(checked.fields, baseline.fields + 2);
    assert_eq!(checked.dynamic_fields, baseline.dynamic_fields + 1);
    let initial_elf = parse_pie(&initial.image).unwrap();
    let old = |name: &[u8]| initial_elf.sections.iter().find(|s| s.name == name).unwrap();
    let out = parse_pie(&edit.image).unwrap();
    let section = |name: &[u8]| out.sections.iter().find(|s| s.name == name).unwrap();
    let code = section(b".bald.text");
    let stub = code.offset + code.size - 8;
    let entry = out.entry;
    let start = &edit.image[entry as usize..];
    let main_field = if start.starts_with(&[0xf3, 0x0f, 0x1e, 0xfa]) { 27 } else { 23 };
    let original = initial_elf.symbols.iter().find(|s| s.name == b"main").unwrap().value;
    let main = out.symbols.iter().find(|s| s.name == b"main").unwrap().value;
    assert_eq!(main, code.addr);
    assert_eq!(edit.image[original as usize], 0xe9);
    assert_eq!(&edit.image[stub as usize..stub as usize + 2], &[0xff, 0x25]);
    let rela = section(b".rela.dyn");
    let at = rela.offset + rela.size - 24;
    let word = |p: u64| u64::from_le_bytes(edit.image[p as usize..][..8].try_into().unwrap());
    assert_eq!(word(at - 16) as u32, 5); // R_X86_64_COPY
    assert_eq!(word(at + 8) as u32, 6); // R_X86_64_GLOB_DAT
    let row = word(at + 8) >> 32;
    let target = word(at);
    let symbol = section(b".dynsym").offset + row * 24;
    let name = section(b".dynstr").offset + (word(symbol) & 0xffff_ffff);
    assert_eq!(&edit.image[name as usize..][..5], b"puts\0");
    let mut cases = vec![
        (original, "forwarding jump"),
        (original + 1, "forwarding jump"),
        (original + 5, "unexplained released code"),
        (entry + main_field, "relocation"),
        (code.offset + 16, "relocation"),
        (stub, "replacement text tail"),
        (stub + 2, "GLOB_DAT"),
        (stub + 7, "replacement text tail"),
        (at, "GLOB_DAT"),
        (at + 8, "incremental import slot"),
        (at + 16, "GLOB_DAT"),
        (at + 24, "incremental spare"),
        (target, "GOT spare"),
        (symbol + 4, "symbol metadata"),
        (name, "import"),
        (section(b".gnu.version").offset + row * 2, "version"),
    ];
    // Both the original table bytes and all intervening reserved space
    // are accounted for, even though no loader read relies on them.
    for name in [b".gnu.hash".as_slice(), b".dynstr", b".dynsym", b".gnu.version"] {
        let s = section(name);
        assert!(s.addr > section(b".bald.rodata").addr);
        cases.push((old(name).offset, "retired dynamic tables"));
        cases.push((s.offset + s.size, "loader table reserve"));
    }
    assert!(matches!(validate_invocation(&edit.invocation, &edit.image),
        Err(Error::Unsupported(s)) if s.contains("checked initial link")));
    let dynamic = section(b".dynamic");
    let tag = dynamic.data.as_chunks::<16>().0.iter().position(|pair| pair[..8] == 6u64.to_le_bytes()).unwrap();
    let pointer = (dynamic.offset as usize) + tag * 16 + 8;
    let mut edit = edit;
    for (offset, reason) in cases {
        edit.image[offset as usize] ^= 1;
        let result = bald_validate::validate_after(&initial, &edit);
        assert!(matches!(&result, Err(Error::Contradiction(s)) if s.contains(reason)), "{offset:#x}: {result:?}");
        edit.image[offset as usize] ^= 1;
    }

    // The old table is still byte-for-byte present. The loader must
    // be directed to the live one carrying the newly imported row.
    edit.image[pointer..pointer + 8].copy_from_slice(&old(b".dynsym").addr.to_le_bytes());
    let result = bald_validate::validate_after(&initial, &edit);
    assert!(matches!(&result, Err(Error::Contradiction(s)) if s.contains("dynamic")), "{result:?}");
}

#[test]
#[ignore = "requires GCC, glibc, Bald and the link_snapshot example"]
fn only_a_verified_intermediate_copy_can_justify_inactive_extension_bytes() {
    let temp = setup();
    let dir = temp.path();
    let mut initial = link(dir, 0, 42);
    getter(dir, true, false, 1);
    let mut first = link(dir, 1, 43);
    getter(dir, false, true, 0);
    let second = link(dir, 2, 44);
    getter(dir, true, false, 1);
    let grown = fs::read_to_string(dir.join("input.s")).unwrap().replace(".Lvalue:", ".asciz \"extra\"\n.Lvalue:");
    assemble(dir, "x.o", &grown);
    let mut third = link(dir, 3, 44);
    let elf = parse_pie(&third.image).unwrap();
    let copy = elf.sections.iter().find(|s| s.name == b".bald.rodata").unwrap();
    let offset = copy.offset as usize;
    let (field, stale) = redirect(&elf, b"getx", copy.addr);
    assert_eq!(copy.data, b"\x15\0\x0a\0extra\0\x15\0");
    let mut history = bald_validate::HostedHistory::start(&initial).unwrap();
    let result = history.validate(&third);
    assert!(matches!(&result,Err(Error::Unsupported(s)) if s.contains("no unique read-only extension")), "{result:?}");
    let verify = history.validate(&first).unwrap();
    history.validate(&second).unwrap();
    for at in 0..2 {
        third.image[offset + at] ^= 1;
        let result = history.validate(&third);
        assert!(
            matches!(&result,Err(Error::Contradiction(s)) if s.contains("changed inactive extension")),
            "{result:?}"
        );
        third.image[offset + at] ^= 1;
    }
    let original = third.image[field.clone()].to_vec();
    third.image[field.clone()].copy_from_slice(&stale);
    let result = history.validate(&third);
    assert!(
        matches!(&result,Err(Error::Contradiction(s)) if s.contains("wrong read-only extension anchor")),
        "{result:?}"
    );
    third.image[field].copy_from_slice(&original);
    let grown = history.validate(&third).unwrap();
    assert_eq!(grown.bytes, verify.bytes + 6);
    // A failed reset keeps existing evidence. A successful independent
    // publication discards the old extension, including any inactive copy.
    let old =
        parse_pie(&initial.image).unwrap().sections.iter().find(|s| s.name == b".rodata").unwrap().offset as usize;
    initial.image[old] ^= 1;
    assert!(history.validate(&initial).is_err());
    initial.image[old] ^= 1;
    assert_eq!(history.validate(&third).unwrap(), grown);
    history.validate(&initial).unwrap();
    let result = history.validate(&third);
    assert!(matches!(&result,Err(Error::Unsupported(s)) if s.contains("no unique read-only extension")), "{result:?}");

    // A damaged first image cannot provide evidence even when its
    // replacement strings are correct. Verify a later check fails, too.
    let elf = parse_pie(&first.image).unwrap();
    let x = elf.symbols.iter().find(|s| s.name == b"getx").unwrap();
    let code = elf.sections[x.section];
    let immediate = (code.offset + x.value - code.addr + 9) as usize;
    first.image[immediate] ^= 1;
    assert!(matches!(history.validate(&first), Err(Error::Contradiction(_))));
    let result = history.validate(&third);
    assert!(matches!(&result,Err(Error::Unsupported(s)) if s.contains("no unique read-only extension")), "{result:?}");
    first.image[immediate] ^= 1;
    history.validate(&first).unwrap();
    assert_eq!(history.validate(&third).unwrap(), grown);
}

#[test]
#[ignore = "requires GCC, glibc, Bald and the link_snapshot example"]
fn adding_and_removing_a_function_changes_live_frames_and_retires_only_old_rows() {
    for (adding, literal) in [(true, true), (false, true), (true, false), (false, false)] {
        let temp = setup();
        let dir = temp.path();
        let build = |stage, helper| {
            let (load, data) = if literal {
                (
                    "movzbl .Lvalue(%rip),%eax",
                    r#"
                    .section .rodata.str1.1,"aMS",@progbits,1
                .Lvalue:
                    .byte 20,0
                "#,
                )
            } else {
                ("movl $20,%eax", "")
            };
            let tail = if helper {
                r#"
                    jmp helper
                    .cfi_endproc
                    .size getx,.-getx
                    .section .text.helper,"ax",@progbits
                    .type helper,@function
                helper:
                    .cfi_startproc
                    addl $7,%eax
                    movl %eax,%edi
                    jmp gety
                    .cfi_endproc
                    .size helper,.-helper
                "#
            } else {
                r#"
                    addl $6,%eax
                    movl %eax,%edi
                    jmp gety
                    .cfi_endproc
                    .size getx,.-getx
                "#
            };
            let source = format!(
                r#"
                    .section .text.getx,"ax",@progbits
                    .globl getx
                    .type getx,@function
                getx:
                    .cfi_startproc
                    {load}
                    {tail}
                    {data}
                "#
            );
            assemble(dir, "x.o", &source);
            link(dir, stage, if helper { 43 } else { 42 })
        };
        let initial = build(0, !adding);
        let mut edit = build(1, adding);
        let count = validate_invocation(&initial.invocation, &initial.image).unwrap().frames;
        let result = bald_validate::validate_after(&initial, &edit).unwrap();
        assert_eq!(result.frames, if adding { count + 1 } else { count - 1 });
        let elf = parse_pie(&edit.image).unwrap();
        let header = elf.sections.iter().find(|s| s.name == b".eh_frame_hdr").unwrap();
        let frames = elf.sections.iter().find(|s| s.name == b".eh_frame").unwrap();
        let target = if adding { b"helper".as_slice() } else { b"getx" };
        let function = elf.symbols.iter().find(|s| s.name == target).unwrap();
        let rows = header.data[12..].as_chunks::<8>().0;
        let row = rows
            .iter()
            .position(|r| {
                let disp = i32::from_le_bytes(r[..4].try_into().unwrap());
                header.addr.checked_add_signed(i64::from(disp)) == Some(function.value)
            })
            .unwrap();
        let fde =
            header.addr.checked_add_signed(i64::from(i32::from_le_bytes(rows[row][4..].try_into().unwrap()))).unwrap();
        let code = elf.sections[function.section];
        let mut changes = vec![
            (code.offset + function.value - code.addr, "unrelocated byte"),
            (header.offset + 16 + row as u64 * 8, "search entry"),
            (frames.offset + fde - frames.addr + 12, "wrong range"),
            (header.offset + header.size + 8, "invalid incremental spare"),
        ];
        if !adding {
            changes.push((header.offset + header.size, "retired frame search rows changed"));
            // The original caller still reaches the cold entry. Only a
            // forwarding jump to the same live definition is admissible.
            let cold = parse_pie(&initial.image).unwrap();
            let old = cold.symbols.iter().find(|s| s.name == b"getx").unwrap();
            let text = elf.sections.iter().find(|s| s.name == b".text").unwrap();
            let site = text.offset + old.value - text.addr;
            assert_eq!(edit.image[site as usize], 0xe9);
            changes.push((site + 1, "invalid forwarding jump"));
            changes.push((site + 5, "unexplained released code"));
        }
        for (at, why) in changes {
            edit.image[at as usize] ^= 1;
            let result = bald_validate::validate_after(&initial, &edit);
            assert!(matches!(&result,Err(Error::Contradiction(s)) if s.contains(why)), "{why}: {result:?}");
            edit.image[at as usize] ^= 1;
        }
    }
}

#[test]
#[ignore = "requires GCC, glibc, Bald and the link_snapshot example"]
fn unchanged_suffix_still_belongs_to_the_replaced_string() {
    let temp = setup();
    let dir = temp.path();
    let getter = |value| {
        assemble(
            dir,
            "x.o",
            &format!(
                r#"
        .section .text.getx,"ax",@progbits
        .globl getx
        .type getx,@function
    getx:
        .cfi_startproc
        movzbl .Lvalue+1(%rip),%eax
        movzbl .Lsuffix+1(%rip),%ecx
        movzbl .Lsuffix(%rip),%edx
        movzbl .Lvalue(%rip),%edi
        addl %eax,%edi
        jmp gety
        .cfi_endproc
        .size getx,.-getx
        .section .rodata.str1.1,"aMS",@progbits,1
    .Lvalue:
        .byte {value}
    .Lsuffix:
        .byte 20,0
    "#
            ),
        )
    };
    getter(19);
    let cold = link(dir, 0, 55);
    getter(21);
    let mut edit = link(dir, 1, 57);
    bald_validate::validate_after(&cold, &edit).unwrap();
    let elf = parse_pie(&edit.image).unwrap();
    let section = |name: &[u8]| elf.sections.iter().find(|s| s.name == name).unwrap();
    let old = section(b".rodata");
    let new = section(b".bald.rodata");
    let offset = old.data.windows(3).position(|s| s == [19, 20, 0]).unwrap();
    assert_eq!(new.data, [21, 20, 0]);
    // A reference into the original string, a suffix label and its
    // terminator all touch identical bytes in the retired copy. Each
    // displacement must still be relative to the new base.
    let getx = elf.symbols.iter().find(|s| s.name == b"getx").unwrap();
    let code = elf.sections[getx.section];
    let mut mutations = Vec::new();
    for (instruction, addend) in [(0, 1), (7, 2), (14, 1)] {
        let pc = getx.value + instruction;
        let field = (code.offset + pc - code.addr + 3) as usize;
        let disp = |target: u64| i32::try_from(i128::from(target) - i128::from(pc + 7)).unwrap().to_le_bytes();
        assert_eq!(edit.image[field..field + 4], disp(new.addr + addend));
        for target in [old.addr + offset as u64 + addend, new.addr + new.size] {
            mutations.push((field, disp(target), disp(new.addr + addend)));
        }
    }
    for (field, wrong, original) in mutations {
        edit.image[field..field + 4].copy_from_slice(&wrong);
        let err = bald_validate::validate_after(&cold, &edit).unwrap_err();
        assert!(matches!(&err,Error::Contradiction(s) if s.contains("anchor")), "{err}");
        edit.image[field..field + 4].copy_from_slice(&original);
    }
}

#[test]
#[ignore = "requires GCC, glibc, Bald and the link_snapshot example"]
fn local_helpers_in_two_edited_inputs_keep_their_individual_owners() {
    let temp = setup();
    let dir = temp.path();
    let build = |stage: u8| {
        for (file, name, byte, amount, tail) in
            [("x.o", "getx", 10, 1, "mov %eax,%edi; jmp gety"), ("y.o", "gety", 20, 2, "add %edi,%eax; ret")]
        {
            let text = format!(
                r#"
                .section .text.{name},"ax"
                .globl {name}
                .type {name},@function
            {name}:
                .cfi_startproc
                call helper
                {tail}
                .cfi_endproc
                .size {name},.-{name}
                .section .text.helper,"ax"
                .local helper
                .type helper,@function
            helper:
                .cfi_startproc
                movzbl .Ltag(%rip),%eax
                add ${amount},%eax
                .rept {growth}
                nop
                .endr
                ret
                .cfi_endproc
                .size helper,.-helper
                .section .rodata.str1.1,"aMS",@progbits,1
            .Ltag:
                .byte {value},0
            "#,
                growth = u32::from(stage) * 128,
                value = byte + stage
            );
            assemble(dir, file, &text);
        }
        link_objects(dir, stage, 33 + i32::from(stage) * 2, &["x.o", "y.o"])
    };
    let initial = build(0);
    let mut edit = build(1);
    bald_validate::validate_after(&initial, &edit).unwrap();
    let elf = parse_pie(&edit.image).unwrap();
    let extension = elf.sections.iter().position(|s| s.name == b".bald.text").unwrap();
    assert_eq!(elf.symbols.iter().filter(|s| s.name == b"helper" && s.section == extension).count(), 2);
    let call = |name: &[u8]| {
        let sym = elf.symbols.iter().find(|s| s.name == name).unwrap();
        let section = elf.sections[sym.section];
        let site = (section.offset + sym.value - section.addr) as usize;
        assert_eq!(edit.image[site], 0xe8);
        let disp = i32::from_le_bytes(edit.image[site + 1..site + 5].try_into().unwrap());
        (site + 1, sym.value + 5, (sym.value + 5).checked_add_signed(i64::from(disp)).unwrap())
    };
    let (field, next, own) = call(b"getx");
    let (_, _, other) = call(b"gety");
    assert_ne!(own, other);
    let swapped = i32::try_from(i128::from(other) - i128::from(next)).unwrap();
    edit.image[field..field + 4].copy_from_slice(&swapped.to_le_bytes());
    assert!(matches!(bald_validate::validate_after(&initial, &edit), Err(Error::Contradiction(_))));
}

/// A temporary directory marked as a cache (`CACHEDIR.TAG`), as Cargo marks
/// `target/`. Links that run without HOME keep their default relink cache
/// beside the output only there, and incremental edits need it.
fn cache_tempdir() -> tempfile::TempDir {
    let dir = tempfile::tempdir().unwrap();
    std::fs::write(dir.path().join("CACHEDIR.TAG"), "Signature: 8a477f597d28d172789f06886806bc55\n").unwrap();
    dir
}
