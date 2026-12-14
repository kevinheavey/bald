#![cfg(all(target_arch = "x86_64", target_os = "linux", not(kani)))]
#![forbid(unsafe_code)]

use bald_validate::{Error, Options, validate};
use bald_validate_invocation::{Driver, Icf};
use std::fs;
use std::os::unix::process::CommandExt;
use std::path::Path;
use std::process::Command;

const SOURCE: &str = r#"
.section .text.start,"ax"
.globl _start
.type _start,@function
_start:
 call one
 call two
 call three
 ret
.size _start,.-_start
.macro fn name,target
 .section .text.\name,"ax"
 .global \name
 .type \name,@function
 \name:
 mov \target(%rip),%eax
 ret
 .size \name,.-\name
.endm
fn one,a
fn two,a
fn three,b
fn unused,b
.globl alias
.set alias,one
.local local_alias
.set local_alias,two
.data
.globl a,b
a: .long 4
b: .long 4
.quad one, two, three
.section .note.GNU-stack,"",@progbits
"#;

fn run(dir: &Path, cmd: &mut Command) {
    let output = cmd.current_dir(dir).output().unwrap();
    assert!(output.status.success(), "{cmd:?} {output:?}");
}

fn object(dir: &Path) -> Vec<u8> {
    fs::write(dir.join("input.s"), SOURCE).unwrap();
    run(dir, Command::new("as").args(["input.s", "-o", "input.o"]));
    fs::read(dir.join("input.o")).unwrap()
}

fn link(dir: &Path, lld: bool, args: &[&str]) -> Vec<u8> {
    let driver = if lld { "ld.lld" } else { "ld.bfd" };
    let mut ld = if let Some(path) = std::env::var_os("BALD_INTERNAL_TEST_GC_LINKER") {
        let mut cmd = Command::new(fs::canonicalize(path).unwrap());
        cmd.arg0(driver).args(["--no-fork", "--no-incremental"]);
        cmd
    } else {
        Command::new(driver)
    };
    run(dir, ld.args(args).args(["--gc-sections", "input.o", "-o", "out"]));
    fs::read(dir.join("out")).unwrap()
}

#[test]
fn folds_share_a_record_and_preserve_the_target_name() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let input = object(dir);
    let options = Options {
        gc_sections: true,
        icf: Some(Icf::All),
        emit_relocs: true,
        driver: Some(Driver::Lld),
        ..Options::default()
    };
    for pie in [false, true] {
        if pie && std::env::var_os("BALD_INTERNAL_TEST_GC_LINKER").is_none() {
            continue;
        }
        let options = Options { pie: pie.then_some(bald_validate_pie::Mode::Rela), ..options };
        let mut image = link(dir, true, &[if pie { "-pie" } else { "-static" }, "--icf=all", "--emit-relocs"]);
        let report = validate(&options, &[&input], &image).unwrap();
        assert_eq!((report.folded, report.fields, report.retained_fields), (1, 9, 8));
        assert_eq!(report.dynamic_fields, if pie { 3 } else { 0 });
        let out = if pie { bald_validate_elf::parse_pie(&image) } else { bald_validate_elf::parse(&image) }.unwrap();
        let index = |name: &[u8]| out.symbols.iter().position(|s| s.name == name).unwrap() as u32;
        let refs = out.sections.iter().find(|s| s.name == b".rela.data").unwrap();
        let at = refs.offset as usize
            + refs.data.as_chunks::<24>().0.iter().position(|row| row[12..16] == index(b"one").to_le_bytes()).unwrap()
                * 24
            + 12;
        // Both symbols have the same address. Swapping only the symbolic
        // record cannot be detected by recomputing the applied pointer.
        let other = index(b"two").to_le_bytes();
        image[at..at + 4].copy_from_slice(&other);
        assert!(
            matches!(validate(&options,&[&input],&image),Err(Error::Contradiction(s)) if s.contains("wrong retained relocation type or symbol"))
        );
    }
}

#[test]
fn stripped_classes_are_anchored_by_direct_branches() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let input = object(dir);
    let options = Options {
        gc_sections: true,
        icf: Some(Icf::All),
        stripped: true,
        driver: Some(Driver::Lld),
        ..Options::default()
    };
    let mut image = link(dir, true, &["-static", "--icf=all", "--strip-all"]);
    for names in [&[][..], &[b"missing".as_slice(), b"local_alias"]] {
        let result = validate(&Options { keep_unique: names, ..options }, &[&input], &image).unwrap();
        assert_eq!(result.folded, 1);
    }
    for policy in [Options { icf: Some(Icf::Safe), ..options }, Options { keep_unique: &[b"alias"], ..options }] {
        assert!(matches!(validate(&policy,&[&input],&image),Err(Error::Contradiction(s)) if s.contains("unique")));
    }
    // Redirect the second call to an equally sized, but different, body.
    let out = bald_validate_elf::parse(&image).unwrap();
    let text = out.sections.iter().find(|s| s.name == b".text").unwrap();
    let at = text.offset as usize + 6;
    let target = i32::from_le_bytes(text.data[11..15].try_into().unwrap()) + 5;
    image[at..at + 4].copy_from_slice(&target.to_le_bytes());
    assert!(
        matches!(validate(&options,&[&input],&image),Err(Error::Contradiction(s)) if s.contains("disagree on relocation"))
    );
}

#[test]
fn retained_and_dynamic_records_are_independent() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let input = object(dir);
    let options = Options {
        gc_sections: true,
        pie: Some(bald_validate_pie::Mode::Rela),
        emit_relocs: true,
        driver: Some(Driver::Gnu),
        ..Options::default()
    };
    let image = link(dir, false, &["-pie", "--no-dynamic-linker", "--emit-relocs"]);
    let report = validate(&options, &[&input], &image).unwrap();
    assert_eq!((report.dynamic_fields, report.retained_fields), (3, 9));
    let out = bald_validate_elf::parse_pie(&image).unwrap();
    for name in [b".rela.data".as_slice(), b".rela.dyn"] {
        let mut wrong = image.clone();
        let table = out.sections.iter().find(|s| s.name == name).unwrap();
        wrong[table.offset as usize + 16] ^= 1;
        assert!(matches!(validate(&options, &[&input], &wrong), Err(Error::Contradiction(_))));
    }
}

#[test]
fn stripped_retained_table_follows_the_personality() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let input = object(dir);
    let options = Options {
        gc_sections: true,
        stripped: true,
        emit_relocs: true,
        driver: Some(Driver::Gnu),
        ..Options::default()
    };
    if std::env::var_os("BALD_INTERNAL_TEST_GC_LINKER").is_some() {
        for mode in ["-static", "-pie"] {
            let mut image = link(dir, false, &[mode, "--emit-relocs", "--strip-all", "--icf=all"]);
            let pie = (mode == "-pie").then_some(bald_validate_pie::Mode::Rela);
            let folded = Options { icf: Some(Icf::All), pie, ..options };
            let c = validate(&folded, &[&input], &image).unwrap();
            assert_eq!((c.folded, c.retained_fields), (1, 8));
            let elf =
                if pie.is_some() { bald_validate_elf::parse_pie(&image) } else { bald_validate_elf::parse(&image) }
                    .unwrap();
            let relas = elf.sections.iter().find(|s| s.name == b".rela.text").unwrap();
            let at = relas.offset as usize + 16;
            image[at] ^= 1;
            assert!(matches!(validate(&folded, &[&input], &image), Err(Error::Contradiction(_))));
        }
    }
    let mut image = link(dir, false, &["-static", "--emit-relocs", "--strip-all"]);
    assert_eq!(validate(&options, &[&input], &image).unwrap().retained_fields, 9);
    assert!(matches!(
        validate(&Options { driver: Some(Driver::Lld), ..options }, &[&input], &image),
        Err(Error::Unsupported(_))
    ));
    let out = bald_validate_elf::parse(&image).unwrap();
    let symtab = out.sections.iter().find(|s| s.name == b".symtab").unwrap();
    let row = out.symbols.iter().position(|s| s.name == b"two").unwrap();
    let at = symtab.offset as usize + 24 * row + 8;
    image[at] ^= 1;
    assert!(matches!(validate(&options, &[&input], &image), Err(Error::Contradiction(_))));
}

#[test]
fn retained_frame_uses_the_named_definition() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    fs::write(
        dir.join("input.s"),
        r#"
.text
.globl _start
.type _start,@function
_start:
.cfi_startproc
ret
.cfi_endproc
.size _start,.-_start
.section .note.GNU-stack,"",@progbits
"#,
    )
    .unwrap();
    run(dir, Command::new("as").args(["input.s", "-o", "input.o"]));
    let mut input = fs::read(dir.join("input.o")).unwrap();
    // The assembler uses a section symbol. Change it to a valid named
    // PC-relative reference before linking and check that name survives.
    let symbol =
        |elf: &bald_validate_elf::Elf<'_>| elf.symbols.iter().position(|s| s.name == b"_start").unwrap() as u32;
    let field = |elf: &bald_validate_elf::Elf<'_>| {
        elf.sections.iter().find(|s| s.name == b".rela.eh_frame").unwrap().offset as usize + 12
    };
    let elf = bald_validate_elf::parse(&input).unwrap();
    let (at, row) = (field(&elf), symbol(&elf));
    input[at..at + 4].copy_from_slice(&row.to_le_bytes());
    fs::write(dir.join("input.o"), &input).unwrap();
    let mut image = link(dir, false, &["-static", "--emit-relocs"]);
    let options = Options { emit_relocs: true, gc_sections: true, driver: Some(Driver::Gnu), ..Options::default() };
    assert_eq!(validate(&options, &[&input], &image).unwrap().retained_fields, 1);
    let elf = bald_validate_elf::parse(&image).unwrap();
    let at = field(&elf);
    let section = elf.symbols[symbol(&elf) as usize].section;
    let other = elf.symbols.iter().position(|s| s.kind == 3 && s.section == section).unwrap() as u32;
    image[at..at + 4].copy_from_slice(&other.to_le_bytes());
    assert!(
        matches!(validate(&options,&[&input],&image),Err(Error::Contradiction(s)) if s.contains("wrong retained relocation type or symbol"))
    );
}

#[test]
fn debug_address_records_follow_the_partial_and_final_link() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    fs::write(
        dir.join("input.s"),
        r#"
.text
.globl _start, other
.type _start,@function
_start: ret
.size _start,.-_start
other: ret
.section .debug_addr,"",@progbits
.long 12
.short 5
.byte 8,0
.quad _start
.section .note.GNU-stack,"",@progbits
"#,
    )
    .unwrap();
    run(dir, Command::new("as").args(["input.s", "-o", "input.o"]));
    let input = fs::read(dir.join("input.o")).unwrap();
    let mut linker = if let Some(path) = std::env::var_os("BALD_INTERNAL_TEST_GC_LINKER") {
        let mut cmd = Command::new(fs::canonicalize(path).unwrap());
        cmd.arg0("ld.bfd").args(["--no-fork", "--no-incremental"]);
        cmd
    } else {
        Command::new("ld.bfd")
    };
    run(dir, linker.args(["-r", "input.o", "-o", "joined.o"]));
    let joined = fs::read(dir.join("joined.o")).unwrap();
    assert_eq!(bald_validate_relocatable::validate(&[&input], &joined).unwrap().fields, 1);
    fs::write(dir.join("input.o"), &joined).unwrap();
    let image = link(dir, false, &["-static", "--emit-relocs"]);
    let options = Options { emit_relocs: true, gc_sections: true, driver: Some(Driver::Gnu), ..Options::default() };
    let report = validate(&options, &[&joined], &image).unwrap();
    assert_eq!((report.fields, report.retained_fields), (0, 1));
    let wrong_name = |bytes: &[u8]| {
        let elf = bald_validate_elf::parse(bytes).unwrap();
        let row = elf.symbols.iter().position(|s| s.name == b"other").unwrap() as u32;
        let at = elf.sections.iter().find(|s| s.name == b".rela.debug_addr").unwrap().offset as usize + 12;
        let mut bad = bytes.to_vec();
        bad[at..at + 4].copy_from_slice(&row.to_le_bytes());
        bad
    };
    assert!(matches!(
        bald_validate_relocatable::validate(&[&input], &wrong_name(&joined)),
        Err(bald_validate_relocatable::Error::Contradiction(_))
    ));
    assert!(
        matches!(validate(&options,&[&joined],&wrong_name(&image)),Err(Error::Contradiction(s)) if s.contains("wrong retained relocation type or symbol"))
    );
    let elf = bald_validate_elf::parse(&image).unwrap();
    let at = elf.sections.iter().find(|s| s.name == b".debug_addr").unwrap().offset as usize + 8;
    let mut bad = image.clone();
    bad[at] ^= 1;
    assert!(
        matches!(validate(&options,&[&joined],&bad),Err(Error::Contradiction(s)) if s.contains("wrong relocated debug bytes"))
    );
}

#[test]
fn folded_code_keeps_absolute_and_common_bindings() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let assemble = |name: &str, s: &str| {
        fs::write(dir.join("input.s"), s).unwrap();
        run(dir, Command::new("as").args(["input.s", "-o", name]));
        fs::read(dir.join(name)).unwrap()
    };
    let code = assemble(
        "input.o",
        r#"
.section .text.start,"ax"
.globl _start
.type _start,@function
_start:
 call first
 call second
 ret
.size _start,.-_start
.macro fn name
.section .text.\name,"ax"
.globl \name
.type \name,@function
\name:
 movabs $constant, %rdx
 lea buffer(%rip),%rcx
 ret
.size \name,.-\name
.endm
fn first
fn second
.section .note.GNU-stack,"",@progbits
"#,
    );
    let data = assemble(
        "provider.o",
        r#"
.globl constant
.set constant,12345
.comm buffer,15,32
.section .note.GNU-stack,"",@progbits
"#,
    );
    let options = Options { driver: Some(Driver::Lld), icf: Some(Icf::All), gc_sections: true, ..Options::default() };
    let image = link(dir, true, &["-static", "--icf=all", "provider.o"]);
    let check = |bytes: &[u8]| validate(&options, &[&data, &code], bytes);
    assert_eq!(check(&image).unwrap().folded, 1);
    let elf = bald_validate_elf::parse(&image).unwrap();
    let first = elf.symbols.iter().find(|s| s.name == b"first").unwrap();
    let text = elf.sections[first.section];
    let at = (text.offset + first.value - text.addr) as usize;
    for delta in [2, 13] {
        let mut bad = image.clone();
        bad[at + delta] ^= 1;
        assert!(matches!(check(&bad),Err(Error::Contradiction(s)) if s.contains("expected target")));
    }
}

#[test]
fn reserved_fold_splits_and_rejoins_after_an_edit() {
    let Some(linker) = std::env::var_os("BALD_INTERNAL_TEST_GC_LINKER") else {
        return;
    };
    for driver in ["ld.bfd", "ld.lld"] {
        let tmp = tempfile::tempdir().unwrap();
        let dir = tmp.path();
        let mut previous = None;
        for folded in [true, false, true] {
            let source = SOURCE.replace("fn two,a", if folded { "fn two,a" } else { "fn two,b+1" });
            fs::write(dir.join("input.s"), source).unwrap();
            run(dir, Command::new("as").args(["input.s", "-o", "input.o"]));
            let args = ["-static", "--incremental", "--no-fork", "--icf=all", "--gc-sections", "input.o", "-o", "out"];
            run(dir, Command::new(&linker).arg0(driver).args(args));
            let mut image = fs::read(dir.join("out")).unwrap();
            let argv: Vec<_> = std::iter::once(driver).chain(args).map(std::ffi::OsString::from).collect();
            let cmd = bald_validate_invocation::capture(dir, &argv).unwrap();
            let check = |data: &[u8]| bald_validate::validate_invocation(&cmd, data);
            assert_eq!(check(&image).unwrap().folded, usize::from(folded));
            if let Some(old) = previous.replace(image.clone()) {
                assert!(matches!(check(&old), Err(Error::Contradiction(_))));
            }
            let elf = bald_validate_elf::parse(&image).unwrap();
            let local = elf.symbols.iter().any(|s| s.name == b"local_alias");
            assert_eq!(local, !folded || driver == "ld.lld");
            let text = elf.sections.iter().find(|s| s.name == b".text").unwrap();
            let slot_end = (text.offset + text.size - 1) as usize;
            image[slot_end] = 0xc3;
            assert!(matches!(check(&image), Err(Error::Contradiction(_))));
        }
    }
}

#[test]
#[ignore = "requires Bald and a filesystem that supports in-place updates"]
fn a_folded_member_can_move_without_retiring_the_representative() {
    let linker = fs::canonicalize(std::env::var_os("BALD_INTERNAL_TEST_GC_LINKER").unwrap()).unwrap();
    for (name, driver) in [("ld.bfd", Driver::Gnu), ("ld.lld", Driver::Lld)] {
        let temp = tempfile::tempdir().unwrap();
        let dir = temp.path();
        let assemble = |name: &str, body: &str| {
            let code = format!(
                r#"
                .section .text.{name},"ax"
                .globl {name}
                .type {name},@function
            {name}:
                .cfi_startproc
                {body}
                ret
                .cfi_endproc
                .size {name},.-{name}
                .section .note.GNU-stack,"",@progbits
            "#
            );
            fs::write(dir.join("code.s"), code).unwrap();
            let path = format!("{name}.o");
            run(dir, Command::new("as").args(["code.s", "-o", &path]));
            fs::read(dir.join(path)).unwrap()
        };
        let entry = assemble("_start", "call one; call two; call three; call thread");
        let thread = assemble(
            "thread",
            r#"
            mov %fs:x@tpoff,%edi
            lea y@tpoff(%rax),%rcx
            .pushsection .tdata,"awT",@progbits
            .balign 4
            .globl x
            x: .long 77
            .popsection
            .pushsection .tbss,"awT",@nobits
            .balign 32
            .globl y
            y: .skip 6
            .popsection
        "#,
        );
        let one = assemble("one", "mov $1,%eax");
        let mut two = assemble("two", "mov $1,%eax");
        let mut three = assemble("three", "mov $3,%eax");
        let mut history = bald_validate::RawHistory::new(Options {
            replaced: true,
            gc_sections: true,
            driver: Some(driver),
            icf: Some(Icf::All),
            ..Options::default()
        });
        for stage in 0..5 {
            match stage {
                1 => two = assemble("two", "mov $2,%eax; .rept 128; nop; .endr"),
                2 => two = assemble("two", "mov $1,%eax"),
                3 => three = assemble("three", "mov $7,%eax; .rept 128; nop; .endr"),
                4 => three = assemble("three", "mov $3,%eax"),
                _ => {}
            }
            let inputs = [entry.as_slice(), &one, &two, &three, &thread];
            run(
                dir,
                Command::new(&linker).arg0(name).args([
                    "--no-fork",
                    "--incremental",
                    "--gc-sections",
                    "--eh-frame-hdr",
                    "--icf=all",
                    "-static",
                    "_start.o",
                    "one.o",
                    "two.o",
                    "three.o",
                    "thread.o",
                    "-o",
                    "out",
                ]),
            );
            let image = fs::read(dir.join("out")).unwrap();
            let elf = bald_validate_elf::parse(&image).unwrap();
            let text = elf.sections.iter().find(|s| s.name == b".text").unwrap();
            let ext = elf.sections.iter().find(|s| s.name == b".bald.text");
            let at = text.offset as usize;
            assert_eq!(ext.is_some(), stage > 0);
            let tdata = elf.sections.iter().find(|s| s.name == b".tdata").unwrap();
            let first = elf.symbols.iter().find(|s| s.name == b"one").unwrap();
            let body = (text.offset + first.value - text.addr) as usize;
            let tls = elf.symbols.iter().find(|s| s.name == b"thread").unwrap();
            let field = (text.offset + tls.value - text.addr + 4) as usize;
            let mut mutations = vec![at + 6, field, body + 1, tdata.offset as usize];
            if stage == 3 {
                assert_eq!(image[body + 6], 0xe9);
                mutations.push(body + 7);
            }
            if stage >= 2 {
                let ext = ext.unwrap();
                let retired = (ext.offset + ext.size - 1) as usize;
                if stage != 3 {
                    assert_eq!(image[retired], 0xcc);
                    mutations.push(retired);
                }
            }
            for field in mutations {
                let mut bad = image.clone();
                bad[field] ^= 1;
                let result = history.validate(&inputs, bad);
                assert!(matches!(&result, Err(Error::Contradiction(_))), "stage {stage}, byte {field}: {result:?}");
            }
            let report = history.validate(&inputs, image).unwrap();
            assert_eq!(report.folded, usize::from(stage == 0));
            assert_eq!(report.frames, if stage == 0 { 4 } else { 5 });
        }
    }
}
