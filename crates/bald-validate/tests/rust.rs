#![cfg(all(target_os = "linux", target_arch = "x86_64", not(kani)))]
#![forbid(unsafe_code)]

// Use the installed sysroot's real rlibs and rustc's unmodified final argv.
use bald_validate::{Error, validate_invocation};
use std::ffi::{OsStr, OsString};
use std::fs;
use std::os::unix::ffi::OsStrExt;
use std::os::unix::fs::PermissionsExt;
use std::process::Command;

#[test]
fn cargo_no_std_static_link() {
    let Some(linker) = std::env::var_os("BALD_INTERNAL_TEST_GC_LINKER") else {
        eprintln!("skipping: BALD_INTERNAL_TEST_GC_LINKER is not set");
        return;
    };
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    let shim = dir.join("ld.lld");
    // Save temporary objects before rustc removes them.
    fs::write(
        &shim,
        r#"#!/bin/bash
set -eu
printf '%s\0' ld.lld "$@" > argv
for arg in "$@"; do case "$arg" in *.o) cp -- "$arg" . ;; esac; done
exec -a ld.lld "$BALD_INTERNAL_TEST_GC_LINKER" "$@"
"#,
    )
    .unwrap();
    fs::set_permissions(&shim, fs::Permissions::from_mode(0o755)).unwrap();
    fs::write(
        dir.join("Cargo.toml"),
        r#"
[workspace]
[package]
name = "hello-capture"
version = "0.1.0"
edition = "2024"
[profile.release]
panic = "abort"
strip = "none"
[dependencies]
rusty = { path = "dep" }
"#,
    )
    .unwrap();
    fs::create_dir_all(dir.join("dep/src")).unwrap();
    fs::write(
        dir.join("dep/Cargo.toml"),
        r#"
[package]
name = "rusty"
version = "0.1.0"
edition = "2024"
"#,
    )
    .unwrap();
    fs::write(
        dir.join("dep/src/lib.rs"),
        r#"#![no_std]
#[inline(never)]
pub fn next(value: u32) -> u32 { value.wrapping_mul(13).wrapping_add(1) }
"#,
    )
    .unwrap();
    fs::create_dir(dir.join("src")).unwrap();
    fs::write(
        dir.join("src/main.rs"),
        r#"#![no_std]
#![no_main]
#[panic_handler]
fn panic(_: &core::panic::PanicInfo<'_>) -> ! { loop {} }
#[unsafe(no_mangle)]
pub extern "C" fn _start() -> ! {
    let mut value = 0;
    loop {
        value = rusty::next(value);
        core::hint::black_box(value);
    }
}
"#,
    )
    .unwrap();
    let result = Command::new("cargo")
        .current_dir(dir)
        .env("BALD_INTERNAL_TEST_GC_LINKER", fs::canonicalize(linker).unwrap())
        .env("CARGO_TARGET_DIR", dir.join("target"))
        .env_remove("CARGO_ENCODED_RUSTFLAGS")
        .env("RUSTFLAGS", format!("-C linker={} -C linker-flavor=ld -C embed-bitcode=yes -C relocation-model=static -C link-arg=--no-incremental -C link-arg=--build-id=none", shim.display()))
        .args(["build", "--release", "--offline"])
        .output()
        .unwrap();
    assert!(result.status.success(), "{result:?}");
    let raw = fs::read(dir.join("argv")).unwrap();
    let args: Vec<OsString> =
        raw.strip_suffix(&[0]).unwrap().split(|b| *b == 0).map(|p| OsStr::from_bytes(p).into()).collect();
    let cmd = bald_validate_invocation::capture_with(dir, &args, |path| {
        if path.extension() == Some(OsStr::new("o")) {
            fs::read(dir.join(path.file_name().unwrap()))
        } else {
            fs::read(path)
        }
    })
    .unwrap();
    assert!(cmd.inputs.iter().any(|i| i.path.extension() == Some(OsStr::new("rlib"))));
    let image = fs::read(dir.join("target/release/hello-capture")).unwrap();
    let verified = validate_invocation(&cmd, &image).unwrap();
    assert!(verified.sections >= 2 && verified.frames >= 2 && verified.fields >= 1);
    let output = bald_validate_elf::parse(&image).unwrap();
    // Change a byte *inside* the pulled dependency, independently of its
    // main object's call-site field.
    let dependency = output.symbols.iter().find(|s| s.kind == 2 && s.name.windows(5).any(|n| n == b"rusty")).unwrap();
    let offset = dependency.value - output.sections[dependency.section].addr;
    for (name, index) in [(".text", offset as usize), (".text", 0), (".eh_frame", 36), (".eh_frame_hdr", 12)] {
        let section = output.sections.iter().find(|s| s.name == name.as_bytes()).unwrap();
        assert!(index < section.data.len());
        let mut bad = image.clone();
        bad[section.offset as usize + index] ^= 1;
        let verdict = validate_invocation(&cmd, &bad);
        assert!(matches!(verdict, Err(Error::Contradiction(_))), "{name}: {verdict:?}");
    }
}

#[test]
fn explicit_static_relro_requires_the_protected_range() {
    use std::os::unix::process::CommandExt;
    let Some(linker) = std::env::var_os("BALD_INTERNAL_TEST_GC_LINKER") else {
        eprintln!("skipping: BALD_INTERNAL_TEST_GC_LINKER is not set");
        return;
    };
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    let source = ".globl _start\n_start: lea table(%rip), %rax\nret\n.section .data.rel.ro,\"aw\",@progbits\ntable: .quad _start\n";
    fs::write(dir.join("table.s"), source).unwrap();
    assert!(Command::new("as").current_dir(dir).args(["-o", "table.o", "table.s"]).status().unwrap().success());
    let args =
        ["ld.lld", "--no-incremental", "--build-id=none", "-z", "relro", "-z", "now", "-O1", "-o", "out", "table.o"];
    let cmd = bald_validate_invocation::capture(dir, &args.map(OsString::from)).unwrap();
    let result = Command::new(fs::canonicalize(linker).unwrap())
        .current_dir(dir)
        .arg0(args[0])
        .args(&args[1..])
        .output()
        .unwrap();
    assert!(result.status.success(), "{result:?}");
    let mut image = fs::read(&cmd.output).unwrap();
    assert_eq!(validate_invocation(&cmd, &image).unwrap().fields, 2);
    let output = bald_validate_elf::parse(&image).unwrap();
    let relro = output.segments.iter().position(|p| p.kind == 0x6474_e552).unwrap();
    let at = output.phoff as usize + relro * 56;
    image[at..at + 4].fill(0);
    let verdict = validate_invocation(&cmd, &image);
    assert!(matches!(verdict, Err(Error::Contradiction(_))), "{verdict:?}");
}
