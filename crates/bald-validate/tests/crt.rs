#![cfg(all(target_arch = "x86_64", target_os = "linux", not(kani)))]
#![forbid(unsafe_code)]

mod common;

use bald_validate::{Error, Options, validate};
use bald_validate_elf::parse;
use common::{assemble, link};
use std::process::Command;

const OPEN: &str = r#"
.section .init,"ax",@progbits
.globl _init
_init: push %rax
.section .fini,"ax",@progbits
.globl _fini
_fini: push %rax
"#;

const CLOSE: &str = r#"
.section .init,"ax",@progbits
pop %rax
ret
.section .fini,"ax",@progbits
pop %rax
ret
"#;

#[test]
fn startup_fragments_fall_through_in_object_order() {
    // The prologues and epilogues are the x86-64 musl convention.
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let prologue = assemble(dir, "crti.o", OPEN);
    let epilogue = assemble(dir, "crtn.o", CLOSE);
    let middle = assemble(
        dir,
        "middle.o",
        r#"
.section .init,"ax",@progbits
call before
.section .fini,"ax",@progbits
call after
.section .text.before,"ax",@progbits
before: mov $3, %ebx
ret
.section .text.after,"ax",@progbits
after: add $4, %ebx
ret
.text
.globl _start
_start:
    xor %ebx,%ebx
    call _init
    call _fini
    mov %ebx,%edi
    mov $60,%eax
    syscall
"#,
    );
    let inputs = [&prologue[..], &middle, &epilogue];
    for gc_sections in [false, true] {
        let options = Options { gc_sections, ..Options::default() };
        let output = link(dir, &["crti.o", "middle.o", "crtn.o"], gc_sections, false);
        let report = validate(&options, &inputs, &output).unwrap();
        assert_eq!((report.sections, report.fields), (9, 4));
        assert_eq!(Command::new(dir.join("out")).status().unwrap().code(), Some(7));
        let image = parse(&output).unwrap();
        for section in image.sections.iter().filter(|s| matches!(s.name, b".init" | b".fini")) {
            for i in 0..section.size {
                let mut wrong = output.clone();
                wrong[(section.offset + i) as usize] ^= 1;
                assert!(matches!(validate(&options, &inputs, &wrong), Err(Error::Contradiction(_))));
            }
        }
        let reordered = link(dir, &["crti.o", "crtn.o", "middle.o"], gc_sections, false);
        assert!(matches!(validate(&options, &inputs, &reordered), Err(Error::Contradiction(_))));
    }
}

#[test]
fn unnamed_fragments_and_only_the_winning_init_and_fini_symbols_are_roots() {
    let dir = tempfile::tempdir().unwrap();
    let dir = dir.path();
    let entry = assemble(dir, "entry.o", ".globl _start\n_start: ret\n");
    let names = r#"
.section .text.begin,"ax",@progbits
.globl _init
_init: ret
.section .text.end,"ax",@progbits
.globl _fini
_fini: ret
"#;
    let weak = assemble(dir, "weak.o", &names.replace(".globl", ".weak").replace("ret", "nop; ret"));
    let strong = assemble(dir, "strong.o", names);
    let anonymous = assemble(dir, "anon.o", ".section .init,\"ax\"\nret\n.section .fini,\"ax\"\nret\n");
    let options = Options { gc_sections: true, stripped: true, ..Options::default() };
    let inputs = [&entry[..], &weak, &strong, &anonymous];
    let full = link(dir, &["entry.o", "weak.o", "strong.o", "anon.o"], true, true);
    let report = validate(&options, &inputs, &full).unwrap();
    assert_eq!((report.sections, report.bytes), (5, 5));
    let lost = link(dir, &["entry.o", "weak.o", "strong.o"], true, true);
    assert!(matches!(validate(&options, &inputs, &lost), Err(Error::Contradiction(_))));
}
