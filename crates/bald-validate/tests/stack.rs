#![cfg(all(target_arch = "x86_64", target_os = "linux", not(kani)))]
#![forbid(unsafe_code)]

mod common;

use bald_validate::{Error, Options, validate, validate_invocation};
use bald_validate_elf::parse;
use bald_validate_invocation::capture;
use common::{assemble, link};

// Take a real link with one ordinary input marker. Changing just the
// segment permissions must also require changing the invocation.
#[test]
fn executable_stack_requires_a_matching_declaration_or_request() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let object = assemble(dir, "entry.o", ".globl _start\n_start: ret\n.section .note.GNU-stack,\"\",@progbits\n");
    let plain = link(dir, &["entry.o"], false, false);
    let image = parse(&plain).unwrap();
    let stack = image.segments.iter().position(|p| p.kind == 0x6474e551).unwrap();
    let mut executable = plain.clone();
    executable[image.phoff as usize + 56 * stack + 4] |= 1;
    let validate_ordinary = |bytes| validate(&Options::default(), &[&object], bytes);
    validate_ordinary(&plain).unwrap();
    assert!(matches!(validate_ordinary(&executable), Err(Error::Contradiction(_))));
    let command = |first: &str, last: &str| {
        let args =
            ["ld.bfd", "--no-incremental", "--build-id=none", "-e", "_start", "-z", first, "-z", last, "entry.o"];
        capture(dir, &args.map(Into::into)).unwrap()
    };
    let yes = command("noexecstack", "execstack");
    let no = command("execstack", "noexecstack");
    validate_invocation(&yes, &executable).unwrap();
    validate_invocation(&no, &plain).unwrap();
    assert!(matches!(validate_invocation(&yes, &plain), Err(Error::Contradiction(_))));
    assert!(matches!(validate_invocation(&no, &executable), Err(Error::Contradiction(_))));
}
