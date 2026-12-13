#![cfg(all(target_os = "linux", target_arch = "x86_64", not(kani)))]
#![forbid(unsafe_code)]

//! Real compiler driver invocation with a separate native override, an
//! inlinable IR function and a dynamic import from the C runtime.
use bald_validate::Error;
use bald_validate_capture::{replay, replay_with};
use bald_validate_lto::driver::{discover, validate};
use std::fs;
use std::os::unix::fs::{PermissionsExt, symlink};
use std::path::Path;
use std::process::Command;

fn run(cwd: &Path, cmd: &mut Command) {
    let output = cmd.current_dir(cwd).output().unwrap();
    assert!(output.status.success(), "{cmd:?}: {output:?}");
}

#[test]
#[ignore = "requires Clang, LTO-enabled Bald, LLVMgold, glibc and the capture_lto example"]
fn hosted_compiler_link_replays_after_the_originals_disappear() {
    for driver in ["bfd", "lld"] {
        for thin in [false, true] {
            check(driver, thin);
        }
    }
}

fn check(driver: &str, thin: bool) {
    let original = tempfile::tempdir().unwrap();
    let dir = original.path();
    let snapshot = tempfile::tempdir().unwrap();
    let frozen = snapshot.path().join("frozen");
    let tool = |name| fs::canonicalize(std::env::var_os(name).unwrap()).unwrap();
    let shim = dir.join("shim");
    fs::create_dir(&shim).unwrap();
    let name = format!("ld.{driver}");
    let linker = dir.join(&name);
    symlink(tool("BALD_INTERNAL_TEST_LTO_LINKER"), &linker).unwrap();
    let wrapper = shim.join(name);
    fs::write(&wrapper, "#!/bin/sh\nexec \"$CAPTURE\" run \"$FROZEN\" \"$DRIVER\" \"$@\" >pin\n").unwrap();
    fs::set_permissions(&wrapper, fs::Permissions::from_mode(0o755)).unwrap();
    fs::write(
        dir.join("main.c"),
        r#"
        extern int putchar(int), native(int), scale(int);
        int main(void) {
            int value = native(scale(7));
            putchar(value);
            return value != 65;
        }
    "#,
    )
    .unwrap();
    fs::write(
        dir.join("scale.c"),
        r#"
        __attribute__((weak)) int native(int x) { return x; }
        int scale(int x) { return x*3; }
    "#,
    )
    .unwrap();
    fs::write(dir.join("native.c"), "int native(int x) {return x+44;}\n").unwrap();
    let mode = if thin { "-flto=thin" } else { "-flto=full" };
    run(dir, Command::new("clang").args(["-c", "-O2", mode, "main.c", "scale.c"]));
    run(dir, Command::new("clang").args(["-c", "-O2", "native.c"]));
    let inputs = if thin { ["native.o", "main.o", "scale.o"] } else { ["main.o", "scale.o", "native.o"] };
    run(
        dir,
        Command::new("clang")
            .env("CAPTURE", tool("BALD_INTERNAL_TEST_LTO_CAPTURE"))
            .env("DRIVER", &linker)
            .env("FROZEN", &frozen)
            .arg(format!("-fuse-ld={driver}"))
            .arg("-B")
            .arg(&shim)
            .args([mode, "-pie", "-Wl,--no-incremental,--no-fork,--save-temps,--build-id=0x1234abcd", "-o", "app"])
            .args(inputs),
    );
    let output = Command::new(dir.join("app")).output().unwrap();
    assert!(output.status.success());
    assert_eq!(output.stdout, b"A");
    let pin = fs::read_to_string(dir.join("pin")).unwrap();
    original.close().unwrap();
    assert!(replay(&frozen, pin.trim()).is_err());
    let (mut saved, extra) = replay_with(&frozen, pin.trim(), discover).unwrap();
    let result = validate(&saved, &extra).unwrap();
    assert_eq!((result.resolutions, result.prevailing, result.imports), (6, 2, thin.then_some(1)));
    assert!(result.native.frames > 0 && result.native.dynamic_fields > 0);

    let reject = |bad: &[Vec<u8>], why: &str| {
        let result = validate(&saved, bad);
        assert!(matches!(&result,Err(Error::Contradiction(s)) if s.contains(why)), "{result:?}");
    };
    let decisions = String::from_utf8(extra[0].clone()).unwrap();
    for (from, to) in [("scale.o,native,l", "scale.o,native,pl"), ("main.o,putchar,", "main.o,putchar,l")] {
        let mut bad = extra.clone();
        bad[0] = decisions.replace(from, to).into_bytes();
        reject(&bad, "resolution");
    }
    if thin {
        let mut bad = extra.clone();
        bad.swap(3, 4);
        reject(&bad, "post-import module");
    }
    let image = bald_validate_elf::parse_pie(&saved.image).unwrap();
    let main = image.symbols.iter().find(|s| s.name == b"main").unwrap();
    let section = image.sections[main.section];
    let at = (section.offset + main.value - section.addr) as usize;
    saved.image[at] ^= 1;
    let err = validate(&saved, &extra).unwrap_err();
    assert!(matches!(&err,Error::Contradiction(s) if s.contains("unrelocated byte")), "{err}");

    // The pinned sidecar is required independently of the executable.
    let stored =
        fs::read_dir(&frozen).unwrap().map(|f| f.unwrap().path()).find(|f| fs::read(f).unwrap() == extra[1]).unwrap();
    fs::write(stored, b"changed backend output").unwrap();
    assert!(replay_with(&frozen, pin.trim(), discover).is_err());
}

#[test]
fn discovery_rejects_stale_sidecars_and_unrecognized_plugin_options() {
    // Exercise argument and snapshot handling alone. These tiny files
    // are format markers, never passed to a compiler or accepted as ELF.
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let driver = dir.join("ld.lld");
    fs::write(&driver, b"test").unwrap();
    fs::write(dir.join("app.o"), b"BC\xc0\xde").unwrap();
    let mut dso = [0u8; 18];
    dso[..4].copy_from_slice(b"\x7fELF");
    dso[16] = 3;
    fs::write(dir.join("lib.so"), dso).unwrap();
    let record = |options: &str| bald_validate_capture::Record {
        cwd: dir.into(),
        environment: Default::default(),
        argv: format!("-pie --no-incremental -plugin-opt=mcpu=x86-64 {options} app.o lib.so -o app")
            .split_whitespace()
            .map(str::to_string)
            .collect(),
    };
    let valid = "--save-temps -plugin-opt=thinlto";
    record(valid).prepare_with(&driver, discover).unwrap();
    for options in [
        "-plugin-opt=thinlto",
        "--save-temps --save-temps",
        "--save-temps -plugin-opt=unknown",
        "--save-temps -plugin-opt=thinlto -plugin-opt=thinlto",
    ] {
        assert!(record(options).prepare_with(&driver, discover).is_err());
    }
    fs::write(dir.join("app.o.3.import.bc"), b"stale").unwrap();
    assert!(record(valid).prepare_with(&driver, discover).is_err());
}
