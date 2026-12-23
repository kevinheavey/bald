#![cfg(all(target_arch = "x86_64", target_os = "linux", not(kani)))]
#![forbid(unsafe_code)]

mod common;

use bald_validate::{Error, Options, validate};
use bald_validate_elf::parse;
use bald_validate_invocation::Driver;
use common::{assemble, link, run};
use std::fs;
use std::os::unix::process::CommandExt;
use std::process::Command;

const ENTRY: &str = r#"
.globl _start
.weak target
.hidden target
.type target,@tls_object
_start:
  mov target@GOTTPOFF(%rip), %rax
  ret
.data
.balign 8
.quad target@TPOFF
.long target@TPOFF+3
.zero 4
.section .note.GNU-stack,"",@progbits
"#;

const MODULE: &str = r#"
.section .tdata,"awT",@progbits
.balign 16
.globl other
.type other,@tls_object
other: .quad 5
.section .tbss,"awT",@nobits
.balign 4
zero: .long 0
.section .note.GNU-stack,"",@progbits
"#;

#[test]
fn undefined_weak_offsets_use_the_gnu_thread_pointer_unless_a_winner_exists() {
    let dir = tempfile::tempdir().unwrap();
    let dir = dir.path();
    let entry = assemble(dir, "entry.o", ENTRY);
    for defined in [false, true] {
        let input = if defined { MODULE.replace("other", "target") } else { MODULE.to_owned() };
        let module = assemble(dir, "module.o", &input);
        let output = link(dir, &["entry.o", "module.o"], false, false);
        let check = |bytes: &[u8]| validate(&Options::default(), &[&entry, &module], bytes);
        assert_eq!(check(&output).unwrap().fields, 3);
        let obj = parse(&output).unwrap();
        let data = obj.sections.iter().find(|s| s.name == b".data").unwrap();
        let text = obj.sections.iter().find(|s| s.name == b".text").unwrap();
        let tls = obj.segments.iter().find(|p| p.kind == 7).unwrap();
        let expected = if defined { -16 } else { -(tls.vaddr as i64) - 16 };
        assert_eq!(&data.data[..8], &expected.to_le_bytes());
        for pos in [text.offset + 3, data.offset, data.offset + 8] {
            let mut bad = output.clone();
            bad[pos as usize] ^= 1;
            assert!(matches!(check(&bad), Err(Error::Contradiction(_))));
        }
    }
}

#[test]
fn lld_zero_offset_is_not_selected_by_inspecting_the_output_field() {
    let Some(linker) = std::env::var_os("BALD_INTERNAL_TEST_GC_LINKER") else {
        eprintln!("skipping: BALD_INTERNAL_TEST_GC_LINKER is not set");
        return;
    };
    let dir = tempfile::tempdir().unwrap();
    let dir = dir.path();
    let entry = assemble(dir, "entry.o", ENTRY);
    let module = assemble(dir, "module.o", MODULE);
    run(
        dir,
        Command::new(fs::canonicalize(linker).unwrap()).arg0("ld.lld").args([
            "--no-fork",
            "--no-incremental",
            "-static",
            "-e",
            "_start",
            "-o",
            "out",
            "entry.o",
            "module.o",
        ]),
    );
    let output = fs::read(dir.join("out")).unwrap();
    let options = Options { driver: Some(Driver::Lld), ..Options::default() };
    validate(&options, &[&entry, &module], &output).unwrap();
    let obj = parse(&output).unwrap();
    let data = obj.sections.iter().find(|s| s.name == b".data").unwrap();
    assert_eq!(&data.data[..8], &[0; 8]);
    let offset = data.offset as usize;
    let mut bad = output;
    bad[offset] = 1;
    assert!(matches!(validate(&options, &[&entry, &module], &bad), Err(Error::Contradiction(_))));
}
