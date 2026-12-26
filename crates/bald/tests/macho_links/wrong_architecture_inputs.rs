//! ld64 and ld64.lld skip an input with no code for the target
//! architecture, warning: a universal file without the target's slice, a
//! 32-bit object, bitcode for another CPU, and (silently, in ld64.lld) a thin dylib for another
//! CPU. `-arch_errors_fatal` still refuses them.
use bald_test_support_drivers::write_fixture;
use std::path::{Path, PathBuf};
use std::process::Command;

fn clang(dir: &Path, target: &str, name: &str) -> Option<PathBuf> {
    clang_with(dir, target, name, &[])
}

fn clang_with(dir: &Path, target: &str, name: &str, flags: &[&str]) -> Option<PathBuf> {
    let out = dir.join(name);
    let status = Command::new("clang")
        .arg(format!("--target={target}"))
        .args(flags)
        .args(["-c", "-o"])
        .arg(&out)
        .arg(dir.join("m.c"))
        .status()
        .ok()?;
    status.success().then_some(out)
}

fn universal(dir: &Path, slice: &Path, cputype: u32, subtype: u32) -> PathBuf {
    let body = std::fs::read(slice).unwrap();
    let mut data = Vec::new();
    for word in [0xcafe_babeu32, 1, cputype, subtype, 4096, body.len() as u32, 12] {
        data.extend_from_slice(&word.to_be_bytes());
    }
    data.resize(4096, 0);
    data.extend_from_slice(&body);
    write_fixture(dir.join("fat.o"), data)
}

#[test]
fn inputs_for_other_architectures_are_skipped() {
    let dir = tempfile::tempdir().unwrap();
    let d = dir.path();
    std::fs::write(d.join("m.c"), "int f(void) { return 1; }\n").unwrap();
    let (Some(main), Some(i386), Some(x86), Some(bitcode)) = (
        clang(d, "arm64-apple-macos13", "main.o"),
        clang(d, "i386-apple-macos10.13", "m32.o"),
        clang(d, "x86_64-apple-macos13", "mx.o"),
        // libLTO aborts on a module for another architecture.
        clang_with(d, "x86_64-apple-macos13", "mx.bc", &["-flto"]),
    ) else {
        return;
    };
    let fat = universal(d, &x86, 0x0100_0007, 3);
    let link = |input: &Path, extra: &[&str]| {
        Command::new(bald_test_support_base::bald_executable())
            .args(["-flavor", "darwin", "-arch", "arm64", "-platform_version", "macos", "13.0", "13.0", "-dylib"])
            .args(["-undefined", "dynamic_lookup", "-o"])
            .arg(d.join("out.dylib"))
            .arg(&main)
            .arg(input)
            .args(extra)
            .output()
            .unwrap()
    };
    for (input, warning) in [
        (&i386, "m32.o has architecture i386 which is incompatible with target architecture arm64"),
        (&bitcode, "mx.bc has architecture x86_64 which is incompatible with target architecture arm64"),
        (&fat, "fat.o: ignoring file because it is universal (x86_64) but does not contain the arm64 architecture"),
    ] {
        let output = link(input, &[]);
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert!(output.status.success(), "{stderr}");
        assert!(stderr.contains(warning), "{stderr}");
        assert!(!link(input, &["-arch_errors_fatal"]).status.success());
    }
}

/// Bitcode for another CPU in an archive defines nothing, as ld64 treats it:
/// it must not be selected ahead of a later archive's definition. libLTO
/// compiled the x86_64 module into the arm64 image (or aborted).
#[test]
fn archive_bitcode_for_other_architectures_is_skipped() {
    let dir = tempfile::tempdir().unwrap();
    let d = dir.path();
    let compile = |source: &str, target: &str, name: &str, flags: &[&str]| {
        std::fs::write(d.join("m.c"), source).unwrap();
        clang_with(d, target, name, flags)
    };
    let (Some(main), Some(x86), Some(native)) = (
        compile("int f(void);\nint g(void) { return f(); }\n", "arm64-apple-macos13", "main.o", &["-flto"]),
        compile("int f(void) { return 1; }\n", "x86_64-apple-macos13", "fx.o", &["-flto"]),
        compile("int f(void) { return 7; }\n", "arm64-apple-macos13", "fa.o", &[]),
    ) else {
        return;
    };
    let archive = |name: &str, member: &Path| {
        let path = d.join(name);
        let status = Command::new("llvm-ar").arg("rc").arg(&path).arg(member).status();
        status.is_ok_and(|status| status.success()).then_some(path)
    };
    let (Some(x86_archive), Some(native_archive)) = (archive("libx.a", &x86), archive("libf.a", &native)) else {
        return;
    };
    let out = d.join("out");
    let output = Command::new(bald_test_support_base::bald_executable())
        .args(["-flavor", "darwin", "-arch", "arm64", "-platform_version", "macos", "13.0", "13.0", "-dylib"])
        .args(["-undefined", "dynamic_lookup", "-o"])
        .arg(&out)
        .args([&main, &x86_archive, &native_archive])
        .output()
        .unwrap();
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(output.status.success(), "{stderr}");
    let text = Command::new("llvm-objdump").args(["-d", "--macho"]).arg(&out).output().unwrap();
    let text = String::from_utf8_lossy(&text.stdout);
    let body = text.split("_f:\n").nth(1).unwrap_or_default();
    assert!(body.lines().next().unwrap_or_default().contains("#0x7"), "{text}");
}

/// An archive whose members are all for another architecture defined
/// nothing, silently; ld64.lld warns, naming it. `-arch_errors_fatal`
/// makes an error of that, and of such a member of a `-force_load`ed one.
#[test]
fn archives_for_other_architectures_are_reported() {
    let dir = tempfile::tempdir().unwrap();
    let d = dir.path();
    std::fs::write(d.join("m.c"), "int f(void) { return 1; }\n").unwrap();
    let (Some(main), Some(x86)) = (clang(d, "arm64-apple-macos13", "main.o"), clang(d, "x86_64-apple-macos13", "fx.o"))
    else {
        return;
    };
    let archive = |name: &str, members: &[&Path]| {
        let path = d.join(name);
        let status = Command::new("llvm-ar").arg("rcS").arg(&path).args(members).status();
        status.is_ok_and(|status| status.success()).then_some(path)
    };
    let (Some(foreign), Some(mixed)) = (archive("libx.a", &[&x86]), archive("libm.a", &[&x86, &main])) else {
        return;
    };
    let link = |args: &[&std::ffi::OsStr]| {
        let output = Command::new(bald_test_support_base::bald_executable())
            .args(["-flavor", "darwin", "-arch", "arm64", "-platform_version", "macos", "13.0", "13.0", "-dylib"])
            .args(["-undefined", "dynamic_lookup", "-o"])
            .arg(d.join("out.dylib"))
            .arg(&main)
            .args(args)
            .output()
            .unwrap();
        (output.status.success(), String::from_utf8_lossy(&output.stderr).into_owned())
    };
    let message = "libx.a has architecture x86_64 which is incompatible with target architecture arm64";
    let (linked, stderr) = link(&[foreign.as_ref()]);
    assert!(linked && stderr.contains(message), "{stderr}");
    let (linked, stderr) = link(&[foreign.as_ref(), "-arch_errors_fatal".as_ref()]);
    assert!(!linked && stderr.contains(message), "{stderr}");
    let (linked, stderr) = link(&["-force_load".as_ref(), foreign.as_ref(), "-arch_errors_fatal".as_ref()]);
    assert!(!linked && stderr.contains("libx.a(fx.o) has architecture x86_64"), "{stderr}");
    // The archive still serves the target.
    let (linked, stderr) = link(&[mixed.as_ref()]);
    assert!(linked && !stderr.contains("architecture"), "{stderr}");
}

/// An archive with nothing for the target leaves its definitions missing,
/// so it is named as a lone object is; and warnings come in command-line
/// order however many threads read the inputs.
#[test]
fn archives_for_another_architecture_are_warned_about_in_order() {
    let dir = tempfile::tempdir().unwrap();
    let d = dir.path();
    std::fs::write(d.join("m.c"), "int f(void) { return 1; }\n").unwrap();
    let (Some(main), Some(foreign)) =
        (clang(d, "arm64-apple-macos13", "main.o"), clang(d, "x86_64-apple-macos13", "mx.o"))
    else {
        return;
    };
    let archives: Vec<PathBuf> = (0..24)
        .map(|index| {
            let archive = d.join(format!("lib{index:02}.a"));
            let status =
                bald_test_support_macho::macho::llvm_tool("llvm-ar").arg("rcs").arg(&archive).arg(&foreign).status();
            assert!(status.unwrap().success());
            archive
        })
        .collect();
    let link = |extra: &[&str]| {
        Command::new(bald_test_support_base::bald_executable())
            .args(["-flavor", "darwin", "-arch", "arm64", "-platform_version", "macos", "13.0", "13.0", "-dylib"])
            .args(["-undefined", "dynamic_lookup", "-o"])
            .arg(d.join("out.dylib"))
            .arg(&main)
            .args(&archives)
            .args(extra)
            .output()
            .unwrap()
    };
    for _ in 0..8 {
        let output = link(&["--threads=8"]);
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert!(output.status.success(), "{stderr}");
        let named: Vec<&str> = (stderr.lines())
            .filter_map(|line| line.split_once(" has architecture x86_64 which is incompatible"))
            .map(|(before, _)| before.rsplit(std::path::is_separator).next().unwrap())
            .collect();
        let expected: Vec<String> = (0..24).map(|index| format!("lib{index:02}.a")).collect();
        assert_eq!(named, expected, "{stderr}");
    }
    assert!(!link(&["-arch_errors_fatal"]).status.success());
}
