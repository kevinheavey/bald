//! A debug reference into a discarded COMDAT copy: GNU ld resolves it against
//! the kept copy when both are the same size, LLD writes the tombstone.
#![cfg(all(target_arch = "x86_64", target_os = "linux", not(kani)))]
#![forbid(unsafe_code)]

use bald_validate::{Error, Options, validate};
use bald_validate_invocation::Driver;
use std::fs;
use std::os::unix::process::CommandExt;
use std::path::Path;
use std::process::Command;

/// `f` in a COMDAT group, and a line-table address naming its section.
fn unit(name: &str, padding: usize) -> String {
    format!(
        r#"
.section .text.f,"axG",@progbits,f,comdat
.weak f
.type f,@function
f:
 nop
 .fill {padding},1,0x90
 ret
.size f,.-f
.section .text.{name},"ax",@progbits
.globl {name}
{name}:
 call f
 ret
.section .debug_line,"",@progbits
.quad .text.f+1
.section .note.GNU-stack,"",@progbits
"#
    )
}

fn run(dir: &Path, cmd: &mut Command) {
    let output = cmd.current_dir(dir).output().unwrap();
    assert!(output.status.success(), "{cmd:?} {output:?}");
}

/// Link `_start` with two copies of the group, the second `padding` bytes
/// longer than the first.
fn link(dir: &Path, lld: bool, padding: usize) -> (Vec<Vec<u8>>, Vec<u8>) {
    fs::write(dir.join("a.s"), format!(".globl _start\n_start:\n call b\n{}", unit("a", 0))).unwrap();
    fs::write(dir.join("b.s"), unit("b", padding)).unwrap();
    for name in ["a", "b"] {
        run(dir, Command::new("as").args([&format!("{name}.s"), "-o", &format!("{name}.o")]));
    }
    let driver = if lld { "ld.lld" } else { "ld.bfd" };
    let mut ld = if let Some(path) = std::env::var_os("BALD_INTERNAL_TEST_GC_LINKER") {
        let mut cmd = Command::new(fs::canonicalize(path).unwrap());
        cmd.arg0(driver).args(["--no-fork", "--no-incremental"]);
        cmd
    } else {
        Command::new(driver)
    };
    run(dir, ld.args(["-static", "a.o", "b.o", "-o", "out"]));
    let inputs = ["a.o", "b.o"].map(|name| fs::read(dir.join(name)).unwrap());
    (inputs.into(), fs::read(dir.join("out")).unwrap())
}

/// The two line-table addresses, and where the second one is in the file.
fn addresses(image: &[u8]) -> ([u64; 2], usize) {
    let elf = bald_validate_elf::parse(image).unwrap();
    let lines = elf.sections.iter().find(|s| s.name == b".debug_line").unwrap();
    let field = |at: usize| u64::from_le_bytes(lines.data[at..at + 8].try_into().unwrap());
    ([field(0), field(8)], lines.offset as usize + 8)
}

fn f(image: &[u8]) -> u64 {
    bald_validate_elf::parse(image).unwrap().symbols.iter().find(|s| s.name == b"f").unwrap().value
}

fn check(lld: bool, inputs: &[Vec<u8>], image: &[u8]) -> Result<(), Error> {
    let options = Options { driver: Some(if lld { Driver::Lld } else { Driver::Gnu }), ..Options::default() };
    let inputs: Vec<&[u8]> = inputs.iter().map(Vec::as_slice).collect();
    validate(&options, &inputs, image).map(|_| ())
}

fn with(image: &[u8], at: usize, value: u64) -> Vec<u8> {
    let mut bad = image.to_vec();
    bad[at..at + 8].copy_from_slice(&value.to_le_bytes());
    bad
}

fn wrong(result: Result<(), Error>) -> bool {
    matches!(result, Err(Error::Contradiction(s)) if s.contains("wrong relocated debug bytes"))
}

#[test]
fn gnu_follows_a_kept_twin_of_the_same_size() {
    let tmp = tempfile::tempdir().unwrap();
    let (inputs, image) = link(tmp.path(), false, 0);
    let ([kept, twin], at) = addresses(&image);
    assert_eq!((kept, twin), (f(&image) + 1, f(&image) + 1));
    check(false, &inputs, &image).unwrap();
    // Neither the tombstone nor another address passes for the twin.
    assert!(wrong(check(false, &inputs, &with(&image, at, 0))));
    assert!(wrong(check(false, &inputs, &with(&image, at, twin + 1))));
}

#[test]
fn gnu_tombstones_a_discarded_copy_of_another_size() {
    let tmp = tempfile::tempdir().unwrap();
    let (inputs, image) = link(tmp.path(), false, 4);
    let ([_, twin], at) = addresses(&image);
    assert_eq!(twin, 0);
    check(false, &inputs, &image).unwrap();
    assert!(wrong(check(false, &inputs, &with(&image, at, f(&image) + 1))));
}

#[test]
fn lld_tombstones_a_discarded_copy_of_code() {
    let tmp = tempfile::tempdir().unwrap();
    let (inputs, image) = link(tmp.path(), true, 0);
    let ([_, twin], at) = addresses(&image);
    assert_eq!(twin, 0);
    // ld.lld itself reserves a program header it then drops, which the
    // validator's model of Bald's LLD mode refuses: validate only Bald's link.
    if std::env::var_os("BALD_INTERNAL_TEST_GC_LINKER").is_some() {
        check(true, &inputs, &image).unwrap();
        assert!(wrong(check(true, &inputs, &with(&image, at, f(&image) + 1))));
    }
}
