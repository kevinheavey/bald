#![cfg(all(target_arch = "x86_64", target_os = "linux", not(kani)))]
#![forbid(unsafe_code)]

mod common;

use bald_validate::{Error, Options, validate};
use bald_validate_elf::{Elf, parse};
use common::{assemble, link};

const BEGIN: &str = r#"
.section .tm_clone_table,"aw",@progbits
.balign 8
.type __TMC_LIST__, @object
__TMC_LIST__:
.section .text
.globl _start
.hidden __TMC_END__
_start:
.cfi_startproc
lea .tm_clone_table(%rip), %rdi
lea __TMC_END__(%rip), %rax
lea .data(%rip), %rcx
ret
.cfi_endproc
.data
.balign 8
.quad 1
.bss
.zero 16
"#;

const END: &str = r#"
.section .tm_clone_table,"aw",@progbits
.balign 8
.globl __TMC_END__
.hidden __TMC_END__
.type __TMC_END__, @object
__TMC_END__:
.section .eh_frame,"a",@progbits
.balign 4
.type __FRAME_END__,@object
__FRAME_END__: .long 0
"#;

fn row(image: &Elf<'_>, name: &[u8]) -> usize {
    let table = image.sections.iter().find(|s| s.name == b".symtab").unwrap();
    let index = image.symbols.iter().position(|s| s.name == name).unwrap();
    table.offset as usize + index * 24
}

#[test]
fn empty_clone_table_has_no_storage_but_two_checked_addresses() {
    let dir = tempfile::tempdir().unwrap();
    let dir = dir.path();
    let first = assemble(dir, "begin.o", BEGIN);
    let last = assemble(dir, "end.o", END);
    for gc_sections in [false, true] {
        for stripped in [false, true] {
            let options = Options { gc_sections, stripped, ..Options::default() };
            let output = link(dir, &["begin.o", "end.o"], gc_sections, stripped);
            let check = |bytes: &[u8]| validate(&options, &[&first, &last], bytes);
            let report = check(&output).unwrap();
            assert_eq!((report.fields, report.frames), (3, 1));
            let obj = parse(&output).unwrap();
            let text = obj.sections.iter().find(|s| s.name == b".text").unwrap().offset as usize;
            let mut wrong = output.clone();
            for offset in [text + 3, text + 10] {
                wrong[offset] = wrong[offset].wrapping_add(8);
                assert!(matches!(check(&wrong), Err(Error::Contradiction(_))));
            }
            if !stripped {
                // Both PC-relative fields agree with the corrupted symbol.
                let at = row(&obj, b"__TMC_END__");
                wrong[at + 8] = wrong[at + 8].wrapping_add(8);
                assert!(matches!(check(&wrong), Err(Error::Contradiction(_))));
                let mut wrong = output.clone();
                wrong[at + 6] = 1; // .text cannot own the label after .data.
                assert!(matches!(check(&wrong), Err(Error::Contradiction(_))));
            }
        }
    }
}

#[test]
fn frame_end_is_a_record_boundary_even_when_stripped() {
    let dir = tempfile::tempdir().unwrap();
    let dir = dir.path();
    let first = assemble(dir, "begin.o", BEGIN);
    let last = assemble(dir, "end.o", END);
    for stripped in [false, true] {
        let options = Options { stripped, ..Options::default() };
        let output = link(dir, &["begin.o", "end.o"], false, stripped);
        let check = |bytes: &[u8]| validate(&options, &[&first, &last], bytes);
        let obj = parse(&output).unwrap();
        let frame = obj.sections.iter().find(|s| s.name == b".eh_frame").unwrap();
        let cie = u32::from_le_bytes(frame.data[..4].try_into().unwrap()) as usize;
        let fde = frame.offset as usize + 4 + cie;
        let mut wrong = output.clone();
        wrong[fde] += 4; // Include the zero terminator in the FDE padding.
        assert!(matches!(check(&wrong), Err(Error::Contradiction(reason)) if reason.contains("missing terminator")));
        if !stripped {
            let mut wrong = output.clone();
            wrong[row(&obj, b"__FRAME_END__") + 8] ^= 4;
            assert!(matches!(check(&wrong), Err(Error::Contradiction(_))));
        }
    }
}

#[test]
fn no_other_table_contributions_get_an_exemption() {
    let dir = tempfile::tempdir().unwrap();
    let dir = dir.path();
    let first = assemble(dir, "begin.o", BEGIN);
    assemble(dir, "end.o", END);
    let output = link(dir, &["begin.o", "end.o"], false, true);
    for source in [
        END.replace("__TMC_END__:", "__TMC_END__: .quad 0"),
        END.replace(".balign 8", ".balign 4"),
        END.replace("@object", "@function"),
        END.replace(".long 0", ".long 1"),
        END.replace("__TMC_END__:", "__TMC_END__:\nother_label:"),
    ] {
        let bad = assemble(dir, "bad.o", &source);
        let options = Options { stripped: true, ..Options::default() };
        assert!(matches!(validate(&options, &[&first, &bad], &output), Err(Error::Unsupported(_))));
    }
}
