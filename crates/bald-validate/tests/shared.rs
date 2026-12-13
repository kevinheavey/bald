#![cfg(all(target_arch = "x86_64", target_os = "linux", not(kani)))]
#![forbid(unsafe_code)]

#[expect(dead_code, reason = "this suite links shared objects instead of static executables")]
mod common;

use bald_validate::{Error, Options, validate_library};
use bald_validate_dynsym::{HashStyle, Request};
use bald_validate_elf::parse_pie;
use common::{assemble, run};
use std::fs;
use std::process::Command;

#[test]
fn lookup_and_code_must_agree_with_the_same_input() {
    let dir = tempfile::tempdir().unwrap();
    let dir = dir.path();
    let source = assemble(
        dir,
        "exports.o",
        r#"
        .text
        .globl one
        .type one,@function
        one: mov $1,%eax
        ret
        .size one,.-one
        .symver one, value@V1,remove
        .globl two
        .type two,@function
        two: mov $2,%eax
        ret
        .size two,.-two
        .symver two, value@@V2,remove
        .section .note.GNU-stack,"",@progbits
    "#,
    );
    let versions = b"V1 {}; V2 {};";
    fs::write(dir.join("versions"), versions).unwrap();
    let bald = std::env::var_os("BALD_INTERNAL_TEST_GC_LINKER");
    let mut ld = if let Some(ref path) = bald {
        let mut command = Command::new(fs::canonicalize(path).unwrap());
        command.args(["--no-fork", "--no-incremental", "--threads=1"]);
        command
    } else {
        Command::new("ld.bfd")
    };
    run(
        dir,
        ld.args([
            "-shared",
            "--build-id=none",
            "--hash-style=both",
            "--version-script=versions",
            "-soname",
            "libvalue.so",
            "-o",
            "out",
            "exports.o",
        ]),
    );
    let image = fs::read(dir.join("out")).unwrap();
    let request = Request {
        soname: b"libvalue.so",
        hashes: HashStyle::Both,
        version_script: Some(versions),
        version_symbols: bald.is_none(),
    };
    let inputs = [source.as_slice()];
    let (coverage, lib) = validate_library(&Options::default(), &inputs, &image, request).unwrap();
    assert_eq!(coverage.bytes, 12);
    let current = lib.lookup(b"value", None).unwrap();
    assert_eq!(current.version, Some(b"V2".as_slice()));
    assert_ne!(current.symbol.value, lib.lookup(b"value", Some(b"V1")).unwrap().symbol.value);
    let elf = parse_pie(&image).unwrap();
    let text = elf.sections[current.symbol.section];
    let mut wrong = image.clone();
    wrong[(text.offset + current.symbol.value - text.addr) as usize + 1] = 1;
    assert!(
        matches!(validate_library(&Options::default(),&inputs,&wrong,request),Err(Error::Contradiction(s)) if s.contains("changed contribution"))
    );
    let mut bad_entry = image.clone();
    bad_entry[24..32].copy_from_slice(&current.symbol.value.to_le_bytes());
    assert!(matches!(
        validate_library(&Options::default(), &inputs, &bad_entry, request),
        Err(Error::Contradiction(_))
    ));
}
