#![cfg(all(target_arch = "x86_64", target_os = "linux", not(kani)))]
#![forbid(unsafe_code)]

mod common;

use bald_validate::{Error, Options, validate, validate_invocation};
use bald_validate_elf::parse;
use bald_validate_invocation::capture;
use common::{assemble, link, run};
use std::fs;
use std::os::unix::process::CommandExt;
use std::process::Command;

const TAG: &str = r#"
.section .note.ABI-tag,"a",@note
.balign 4
.type __abi_tag,@object
__abi_tag:
.long 4,16,1
.asciz "GNU"
.long 0,3,2,0
.size __abi_tag,.-__abi_tag
.section .note.GNU-stack,"",@progbits
"#;

fn isa(mask: u32) -> String {
    format!(
        r#"
.section .note.gnu.property,"a",@note
.balign 8
.long 4,16,5
.asciz "GNU"
.long 0xc0008002,4,{mask},0
.section .note.GNU-stack,"",@progbits
"#
    )
}

#[test]
fn linux_abi_note_is_retained_and_isa_requirements_accumulate() {
    let dir = tempfile::tempdir().unwrap();
    let dir = dir.path();
    let entry = assemble(dir, "entry.o", ".globl _start\n_start: ret\n");
    let tag = assemble(dir, "tag.o", &(TAG.to_string() + &isa(1)));
    let level = assemble(dir, "level.o", &isa(6));
    let inputs = [&entry[..], &tag, &level];
    for stripped in [false, true] {
        let options = Options { gc_sections: true, stripped, ..Options::default() };
        let output = link(dir, &["entry.o", "tag.o", "level.o"], true, stripped);
        let check = |bytes: &[u8]| validate(&options, &inputs, bytes);
        let report = check(&output).unwrap();
        assert_eq!((report.sections, report.bytes), (2, 33));
        let image = parse(&output).unwrap();
        let section = |name: &[u8]| image.sections.iter().find(|s| s.name == name).unwrap();
        let abi = section(b".note.ABI-tag");
        let isa = section(b".note.gnu.property");
        assert_eq!(&isa.data[24..28], &7u32.to_le_bytes());
        let index = image.segments.iter().position(|p| p.kind == 4 && p.offset == abi.offset).unwrap();
        let ph = image.phoff as usize + index * 56;
        for pos in [abi.offset as usize + 20, isa.offset as usize + 24, ph, ph + 4, ph + 16, ph + 40] {
            let mut bad = output.clone();
            bad[pos] ^= 1;
            assert!(check(&bad).is_err());
        }
        let mut bad = tag.clone();
        let input = parse(&tag).unwrap();
        let offset = input.sections.iter().find(|s| s.name == b".note.ABI-tag").unwrap().offset as usize;
        bad[offset + 16] = 1; // Non-Linux OS identifier.
        assert!(matches!(validate(&options, &[&entry, &bad, &level], &output), Err(Error::Unsupported(_))));
    }
}

#[test]
fn build_id_and_abi_require_distinct_note_segments() {
    let Some(linker) = std::env::var_os("BALD_INTERNAL_TEST_GC_LINKER") else {
        eprintln!("skipping: BALD_INTERNAL_TEST_GC_LINKER is not set");
        return;
    };
    let dir = tempfile::tempdir().unwrap();
    let dir = dir.path();
    let input = ".globl _start\n_start: ret\n".to_string() + TAG + &isa(1);
    assemble(dir, "entry.o", &input);
    let args = ["ld.bfd", "--no-fork", "--no-incremental", "--build-id=0x1234abcd", "-static", "-o", "out", "entry.o"];
    let command = capture(dir, &args.map(Into::into)).unwrap();
    run(dir, Command::new(fs::canonicalize(linker).unwrap()).arg0(args[0]).args(&args[1..]));
    let output = fs::read(dir.join("out")).unwrap();
    validate_invocation(&command, &output).unwrap();
    let image = parse(&output).unwrap();
    for index in image.segments.iter().enumerate().filter(|(_, s)| s.kind == 4).map(|(i, _)| i) {
        let mut bad = output.clone();
        bad[image.phoff as usize + index * 56] = 0;
        assert!(validate_invocation(&command, &bad).is_err());
    }
}
