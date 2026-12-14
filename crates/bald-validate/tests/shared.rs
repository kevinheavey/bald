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

#[test]
fn shared_archive_origins_have_no_implicit_entry() {
    let Some(linker) = std::env::var_os("BALD_INTERNAL_TEST_GC_LINKER") else { return };
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let entry = ".text\n.globl _start\n_start: ret\n.section .note.GNU-stack,\"\",@progbits\n";
    let source = ".text\n.globl api\n.type api,@function\napi: mov $1,%eax\nret\n.size api,.-api\n.data\n.globl datum\n.type datum,@object\ndatum: .long 3\n.size datum,4\n.section .note.GNU-stack,\"\",@progbits\n";
    let caller = ".text\n.globl call_api\n.type call_api,@function\ncall_api: mov datum@GOTPCREL(%rip),%rax\njmp api@PLT\n.size call_api,.-call_api\n.section .note.GNU-stack,\"\",@progbits\n";
    assemble(dir, "caller.o", caller);
    assemble(dir, "start.o", entry);
    run(dir, Command::new("ar").args(["rcs", "lazy.a", "start.o"]));
    for (archive, flags, thin, lazy) in [
        ("lib.a", "rcs", false, false),
        ("thin.a", "rcsT", true, false),
        ("lib.a", "rcs", false, true),
        ("thin.a", "rcsT", true, true),
    ] {
        assemble(dir, "api.o", source);
        run(dir, Command::new("ar").args([flags, archive, "api.o"]));
        let args = [
            "--no-fork",
            "--no-incremental",
            "-shared",
            "--hash-style=both",
            "-soname",
            "libapi.so",
            "--build-id=none",
            "-o",
            "out",
            "lazy.a",
            if lazy { "caller.o" } else { "--whole-archive" },
            archive,
            "--no-whole-archive",
        ];
        let ld = dir.join("ld.bfd");
        if !ld.exists() {
            std::os::unix::fs::symlink(fs::canonicalize(&linker).unwrap(), &ld).unwrap();
        }
        run(dir, Command::new(&ld).args(args));
        let report = |code| {
            let result = Command::new(env!("CARGO_BIN_EXE_bald-validate"))
                .current_dir(dir)
                .args(["--json", "--invocation", "ld.bfd"])
                .args(args)
                .output()
                .unwrap();
            assert_eq!(result.status.code(), Some(code), "{result:?}");
            let verdict: serde_json::Value = serde_json::from_slice(&result.stdout).unwrap();
            let origins = verdict["profile"]["origins"].as_array().unwrap();
            assert_eq!(origins.len(), 1 + usize::from(lazy));
            let member = origins.last().unwrap();
            assert_eq!(member["operand"], origins.len());
            assert_eq!(member["archive_member"]["name"], "api.o");
            assert_eq!(member["archive_member"]["thin"], thin);
            assert!(verdict["malformed_input"].is_null());
            verdict
        };
        assert_eq!(report(0)["status"], "verified");
        if lazy {
            let mut image = fs::read(dir.join("out")).unwrap();
            let elf = parse_pie(&image).unwrap();
            let text = elf.sections.iter().find(|s| s.name == b".text").unwrap();
            let call = elf.symbols.iter().find(|s| s.name == b"call_api").unwrap();
            let offset = (text.offset + call.value - text.addr) as usize;
            for field in [offset + 3, offset + 8] {
                image[field] ^= 1;
                fs::write(dir.join("out"), &image).unwrap();
                assert_eq!(report(1)["status"], "contradiction");
                image[field] ^= 1;
            }
            fs::write(dir.join("out"), image).unwrap();
        }
        assemble(dir, "api.o", &source.replace("$1", "$2"));
        if !thin {
            run(dir, Command::new("ar").args([flags, archive, "api.o"]));
        }
        assert_eq!(report(1)["status"], "contradiction");
    }
}
