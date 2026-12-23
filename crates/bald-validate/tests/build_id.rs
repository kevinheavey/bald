#![cfg(all(target_os = "linux", target_arch = "x86_64", not(kani)))]
#![forbid(unsafe_code)]

use bald_validate::{Error, validate_invocation};
use bald_validate_elf::parse;
use bald_validate_invocation::{Invocation, capture};
use std::ffi::OsString;
use std::fs;
use std::os::unix::process::CommandExt;
use std::path::Path;
use std::process::Command;

fn assemble(dir: &Path, source: &str) {
    fs::write(dir.join("case.s"), source).unwrap();
    let result = Command::new("as").current_dir(dir).args(["--64", "-o", "case.o", "case.s"]).output().unwrap();
    assert!(result.status.success(), "{result:?}");
}

fn link(dir: &Path, linker: &Path, driver: &str, request: &str) -> (Invocation, Vec<u8>) {
    let argv = [
        driver,
        "--no-fork",
        "--no-incremental",
        "--build-id",
        request,
        "-static",
        "-e",
        "_start",
        "-o",
        "app",
        "case.o",
    ]
    .map(OsString::from);
    let command = capture(dir, &argv).unwrap();
    let result = Command::new(linker).current_dir(dir).arg0(driver).args(&argv[1..]).output().unwrap();
    assert!(result.status.success(), "{result:?}");
    let image = fs::read(&command.output).unwrap();
    validate_invocation(&command, &image).unwrap();
    (command, image)
}

#[test]
fn build_id_and_property_have_distinct_note_segments() {
    let Some(path) = std::env::var_os("BALD_INTERNAL_TEST_GC_LINKER") else {
        eprintln!("skipping: BALD_INTERNAL_TEST_GC_LINKER is not set");
        return;
    };
    let linker = fs::canonicalize(path).unwrap();
    let temp = tempfile::tempdir().unwrap();
    assemble(
        temp.path(),
        r#".text
.globl _start
_start: ret
.section .note.gnu.property,"a",@note
.p2align 3
.long 4,16,5
.asciz "GNU"
.long 0xc0000002,4,3,0
.section .note.GNU-stack,"",@progbits
"#,
    );
    for driver in ["ld.bfd", "ld.lld"] {
        for request in [
            "--build-id",
            "--build-id=sha1",
            "--build-id=tree",
            "--build-id=md5",
            "--build-id=fast",
            "--build-id=sha256",
            "--build-id=0x1234abcd",
            "--build-id=none",
        ] {
            let (command, mut bytes) = link(temp.path(), &linker, driver, request);
            if let Some(s) = parse(&bytes).unwrap().sections.iter().find(|s| s.name == b".note.gnu.build-id") {
                let position = s.offset as usize + 16;
                bytes[position] ^= 1;
                let result = validate_invocation(&command, &bytes);
                assert!(
                    matches!(result, Err(Error::Contradiction(ref why)) if why.contains("build ID descriptor")),
                    "{result:?}"
                );
            }
        }
    }
}

#[test]
fn fast_id_does_not_replace_input_byte_coverage() {
    let Some(path) = std::env::var_os("BALD_INTERNAL_TEST_GC_LINKER") else {
        eprintln!("skipping: BALD_INTERNAL_TEST_GC_LINKER is not set");
        return;
    };
    let linker = fs::canonicalize(path).unwrap();
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    // .rodata begins at 0x2000. Put the live value in the final 128-byte
    // stripe of the first MiB. No binary fixture needs to be checked in.
    let build = |status| {
        assemble(
            dir,
            &format!(
                r#".globl _start
.text
_start:
mov code(%rip),%edi
mov $60,%eax
syscall
.section .rodata,"a",@progbits
.zero 0xfdf80
code: .long {status}
.section .note.GNU-stack,"",@progbits
"#
            ),
        );
        let pair = link(dir, &linker, "ld.bfd", "--build-id=fast");
        let exit = Command::new(&pair.0.output).status().unwrap();
        assert_eq!(exit.code(), Some(status));
        pair
    };
    let (_, old) = build(11);
    let (new, changed) = build(29);
    let id = |image: &[u8]| {
        let elf = parse(image).unwrap();
        let data = elf.sections.iter().find(|s| s.name == b".note.gnu.build-id").unwrap().data;
        u64::from_be_bytes(data[16..].try_into().unwrap())
    };
    eprintln!("fast IDs: {:016x} and {:016x}", id(&old), id(&changed));
    assert_eq!((old[0xfff80], changed[0xfff80]), (11, 29));
    // Regardless of whether the IDs collide, a self-consistent old file
    // paired with the new input must lose on the live input byte.
    let result = validate_invocation(&new, &old);
    assert!(matches!(result, Err(Error::Contradiction(ref why)) if why.contains("unrelocated byte")), "{result:?}");
}
