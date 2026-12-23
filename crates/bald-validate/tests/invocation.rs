#![cfg(all(target_os = "linux", target_arch = "x86_64", not(kani)))]
#![forbid(unsafe_code)]

// GCC supplies its own -L paths and linker defaults. Capture the argv of
// the actual linker, preserving argv[0] rather than resolving its basename.
use std::ffi::OsStr;
use std::fs;
use std::os::unix::ffi::OsStrExt;
use std::os::unix::fs::PermissionsExt;
use std::path::Path;
use std::process::Command;

fn run(cwd: &Path, command: &mut Command) {
    let output = command.current_dir(cwd).output().unwrap();
    assert!(output.status.success(), "{command:?} {output:?}");
}

#[test]
fn gcc_search_rejects_an_image_from_a_lower_priority_archive() {
    let Some(linker) = std::env::var_os("BALD_INTERNAL_TEST_GC_LINKER") else {
        eprintln!("skipping: BALD_INTERNAL_TEST_GC_LINKER is not set");
        return;
    };
    let Some(validator) = std::env::var_os("BALD_INTERNAL_TEST_VALIDATOR") else {
        eprintln!("skipping: BALD_INTERNAL_TEST_VALIDATOR is not set");
        return;
    };
    let linker = fs::canonicalize(linker).unwrap();
    let validator = fs::canonicalize(validator).unwrap();
    let temp = tempfile::tempdir().unwrap();
    let cwd = temp.path();
    let shim = cwd.join("ld.bfd");
    fs::write(
        &shim,
        r#"#!/bin/bash
set -eu
printf '%s\0' "$0" "$@" > argv
exec -a "$0" "$BALD_INTERNAL_TEST_GC_LINKER" "$@"
"#,
    )
    .unwrap();
    fs::set_permissions(shim, fs::Permissions::from_mode(0o755)).unwrap();
    fs::write(
        cwd.join("entry.c"),
        r#"extern int choose(void);
void _start(void) {
    __asm__ volatile ("syscall" : : "a"(60), "D"(choose()) : "rcx", "r11", "memory");
    __builtin_unreachable();
}
"#,
    )
    .unwrap();
    let compile = |file: &str| {
        run(
            cwd,
            Command::new("gcc").args([
                "-O2",
                "-ffreestanding",
                "-fno-asynchronous-unwind-tables",
                "-fno-unwind-tables",
                "-ffunction-sections",
                "-fno-stack-protector",
                "-fcf-protection=none",
                "-fno-pie",
                "-fno-ident",
                "-c",
                file,
            ]),
        )
    };
    compile("entry.c");
    for name in ["early", "late"] {
        fs::create_dir(cwd.join(name)).unwrap();
    }
    let archive = |dir: &str, value: u8| {
        fs::write(cwd.join("provider.c"), format!("int choose(void) {{ return {value}; }}\n")).unwrap();
        compile("provider.c");
        run(cwd, Command::new("ar").args(["crs", &format!("{dir}/libpick.a"), "provider.o"]));
    };
    let link = |expected| {
        run(
            cwd,
            Command::new("gcc").env("BALD_INTERNAL_TEST_GC_LINKER", &linker).arg("-B").arg(cwd).args([
                "-fuse-ld=bfd",
                "-nostdlib",
                "-static",
                "-Wl,--build-id=none,-e,_start,--no-incremental,--gc-sections,--no-fork",
                "-o",
                "app",
                "entry.o",
                "-Learly",
                "-Llate",
                "-lpick",
            ]),
        );
        // Execution is a separate harness cross-check, outside the validator.
        assert_eq!(Command::new(cwd.join("app")).status().unwrap().code(), Some(expected));
    };
    let validate = |expected| {
        let bytes = fs::read(cwd.join("argv")).unwrap();
        let argv = bytes.strip_suffix(&[0]).unwrap().split(|b| *b == 0).map(OsStr::from_bytes);
        let result = Command::new(&validator).current_dir(cwd).arg("--invocation").args(argv).output().unwrap();
        assert_eq!(result.status.code(), Some(expected), "{result:?}");
        if expected == 1 {
            assert!(String::from_utf8_lossy(&result.stderr).contains("unrelocated byte"), "{result:?}");
        }
    };
    archive("late", 11);
    link(11);
    validate(0);
    // Keep every file opened by the original linker unchanged. The new
    // earlier candidate changes the winning definition at the same address.
    archive("early", 29);
    validate(1);
    link(29);
    validate(0);
    fs::remove_file(cwd.join("late/libpick.a")).unwrap();
    validate(0);
}
