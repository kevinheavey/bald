#![cfg(all(target_arch = "x86_64", target_os = "linux", not(kani)))]
#![forbid(unsafe_code)]

mod common;

use bald_validate::{Error, Options, validate};
use bald_validate_elf::parse;
use common::{assemble, link, run};
use std::fs;
use std::process::Command;

const ENTRY: &str = ".globl _start\n_start: ret\n";

// A tiny no-libc runtime. The labels mark the first slot in each known
// sequence. It calls preinit and init forwards and fini backwards. Each
// hook appends its own byte to a buffer, then _start writes the trace.
const RUNTIME: &str = r#"
.globl _start
_start:
    sub $16, %rsp
    mov %rsp, %r12
    lea pre(%rip), %r13
    call *(%r13)
    call *8(%r13)
    lea init(%rip), %r13
    .irp slot,0,8,16,24,32,40
    call *\slot(%r13)
    .endr
    lea fini(%rip), %r13
    .irp slot,24,16,8,0
    call *\slot(%r13)
    .endr
    mov $1, %eax
    mov $1, %edi
    mov %rsp, %rsi
    mov $12, %edx
    syscall
    mov $60, %eax
    xor %edi, %edi
    syscall
.section .note.GNU-stack,"",@progbits
"#;

fn hooks(letter: char, extra: &str) -> String {
    format!(
        r#"
.section .text.hook,"ax",@progbits
.type hook,@function
hook:
    movb ${}, (%r12)
    inc %r12
    ret
.size hook,.-hook
{extra}
.section .preinit_array,"aw",@preinit_array
.balign 8
.quad hook
.section .init_array,"aw",@init_array
.balign 8
.quad hook
.section .fini_array,"aw",@fini_array
.balign 8
.quad hook
.section .note.GNU-stack,"",@progbits
"#,
        letter as u8
    )
}

#[test]
fn prioritised_hooks_run_in_order_and_equal_priorities_are_stable() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let start = assemble(dir, "start.o", RUNTIME);
    let a = assemble(
        dir,
        "a.o",
        &hooks(
            'A',
            r#"
.globl pre, fini
.section .init_array.00500,"aw",@init_array
.quad hook
.section .fini_array.101,"aw",@fini_array
fini: .quad hook
.section .preinit_array,"aw",@preinit_array
pre:
"#,
        ),
    );
    let b = assemble(
        dir,
        "b.o",
        &hooks(
            'B',
            r#"
.globl init
.section .init_array.101,"aw",@init_array
init: .quad hook
.section .init_array.500,"aw",@init_array
.quad hook
.section .init_array.65535,"aw",@init_array
.quad hook
.section .fini_array.00500,"aw",@fini_array
.quad hook
"#,
        ),
    );
    let inputs = [&start[..], &a, &b];
    let options = Options { gc_sections: true, ..Options::default() };
    let output = link(dir, &["start.o", "a.o", "b.o"], true, false);
    let report = validate(&options, &inputs, &output).unwrap();
    assert_eq!(report.fields, 15);
    let run = Command::new(dir.join("out")).output().unwrap();
    assert!(run.status.success());
    // pre: AB, init: B(101) AB(500) B(65535) AB(default), fini: reverse of ABAB.
    assert_eq!(run.stdout, b"ABBABBABBABA");
    let image = parse(&output).unwrap();
    for (name, slot) in [(b".preinit_array".as_slice(), 0), (b".init_array", 1), (b".fini_array", 2)] {
        let s = image.sections.iter().find(|s| s.name == name).unwrap();
        let start = s.offset as usize + slot * 8;
        let mut bad = output.clone();
        bad[start..start + 16].rotate_left(8);
        assert!(matches!(validate(&options, &inputs, &bad), Err(Error::Contradiction(_))));
    }
}

#[test]
fn winning_group_keeps_a_constructor_that_nothing_else_references() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let entry = assemble(dir, "entry.o", ENTRY);
    let first = r#"
.section .text.one,"axG",@progbits,hook,comdat
.globl hook
hook: nop
ret
.section .init_array.00100,"awG",@init_array,hook,comdat
.balign 8
.quad hook
"#;
    let a = assemble(dir, "a.o", first);
    let b = assemble(dir, "b.o", &first.replace("nop", "nop; nop"));
    let inputs = [&entry[..], &a, &b];
    for stripped in [false, true] {
        let options = Options { gc_sections: true, stripped, ..Options::default() };
        let live = link(dir, &["entry.o", "a.o", "b.o"], true, stripped);
        let lost = link(dir, &["entry.o"], true, stripped);
        let wrong = link(dir, &["entry.o", "b.o", "a.o"], true, stripped);
        let report = validate(&options, &inputs, &live).unwrap();
        assert_eq!((report.sections, report.fields, report.bytes), (3, 1, 11));
        for other in [&lost, &wrong] {
            assert!(matches!(validate(&options, &inputs, other), Err(Error::Contradiction(_))));
        }
    }
}

#[test]
fn compiler_generated_arrays_survive_gc_without_entry_references() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let start = assemble(dir, "start.o", ENTRY);
    fs::write(
        dir.join("hooks.c"),
        r#"
static volatile long x;
__attribute__((constructor(65535))) void late(void) { x += 2; }
__attribute__((constructor(101))) void early(void) { x += 1; }
__attribute__((constructor)) void standard(void) { x += 4; }
__attribute__((destructor(101))) void done(void) { x = 0; }
"#,
    )
    .unwrap();
    for compiler in ["gcc", "clang"] {
        let mut command = Command::new(compiler);
        if compiler == "clang" {
            command.arg("-fno-addrsig");
        }
        run(
            dir,
            command.args([
                "-c",
                "-O1",
                "-fno-unwind-tables",
                "-fno-asynchronous-unwind-tables",
                "-fcf-protection=none",
                "-ffunction-sections",
                "-fno-pic",
                "-fno-pie",
                "hooks.c",
                "-o",
                "hooks.o",
            ]),
        );
        let input = fs::read(dir.join("hooks.o")).unwrap();
        for gc_sections in [true, false] {
            let options = Options { gc_sections, ..Options::default() };
            let output = link(dir, &["start.o", "hooks.o"], gc_sections, false);
            let report = validate(&options, &[&start, &input], &output).unwrap();
            assert!(report.fields >= 8);
        }
    }
}

#[test]
fn arrays_require_a_relocation_per_slot_and_matching_output_metadata() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let source = r#"
.globl _start
_start: ret
other: ret
.section .init_array.00042,"aw",@init_array
.balign 8
.quad _start, other
"#;
    let input = assemble(dir, "hooks.o", source);
    let output = link(dir, &["hooks.o"], true, false);
    let options = Options { gc_sections: true, ..Options::default() };
    validate(&options, &[&input], &output).unwrap();
    let image = parse(&output).unwrap();
    let idx = image.sections.iter().position(|s| s.name == b".init_array").unwrap();
    let header = u64::from_le_bytes(output[40..48].try_into().unwrap()) as usize + idx * 64;
    // Type, flags, size, link, info, alignment and entry size.
    for (offset, value) in [(4, 1), (8, 2), (32, 8), (40, 1), (44, 1), (48, 1), (56, 4)] {
        let mut bad = output.clone();
        bad[header + offset] = value;
        assert!(matches!(validate(&options, &[&input], &bad), Err(Error::Contradiction(_))), "{offset}");
    }
    let table = parse(&input).unwrap();
    let rela = table.sections.iter().find(|s| s.name == b".rela.init_array.00042").unwrap();
    for (offset, value) in [(24, 0), (24, 12), (8, 24)] {
        let mut bad = input.clone();
        bad[rela.offset as usize + offset] = value;
        assert!(validate(&options, &[&bad], &output).is_err());
    }
    let missing = assemble(dir, "missing.o", &source.replace("_start, other", "_start, 0"));
    assert!(matches!(validate(&options, &[&missing], &output), Err(Error::Unsupported(_))));
    let literal = assemble(dir, "literal.o", &source.replace("00042", "wrong"));
    assert!(matches!(validate(&options, &[&literal], &output), Err(Error::Unsupported(_))));
}
