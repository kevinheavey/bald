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
            check(driver, thin, false);
            check(driver, thin, true);
        }
    }
}

fn archive_inputs(dir: &Path, mode: &str, alternate: bool) -> Vec<&'static str> {
    fs::write(
        dir.join("main.c"),
        r#"
        extern int putchar(int), scale(int);
        int main(void) {
            int value=scale(7);
            putchar(value);
            return value!=65 && value!=66;
        }
    "#,
    )
    .unwrap();
    fs::write(dir.join("scale.c"), "extern int add(int); int scale(int x) {return add(x*3);}").unwrap();
    let (provider, spare, delta) = if alternate { ("unused.c", "add.c", 45) } else { ("add.c", "unused.c", 44) };
    fs::write(dir.join(provider), format!("int add(int x) {{return x+{delta};}}")).unwrap();
    fs::write(dir.join(spare), "int unused(int x) {return x+3;}").unwrap();
    run(dir, Command::new("clang").args(["-c", "-O2", mode, "main.c", "scale.c", "add.c", "unused.c"]));
    // The dependency comes before the only member initially needed.
    run(dir, Command::new("llvm-ar").args(["rcs", "lib.a", "add.o", "unused.o", "scale.o"]));
    vec!["main.o", "lib.a"]
}

fn direct_inputs(dir: &Path, mode: &str, thin: bool) -> Vec<&'static str> {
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
    // The regular object and IR both import putchar. It is a DSO
    // requirement, never a definition that the backend must generate.
    fs::write(dir.join("native.c"), "extern int putchar(int); int native(int x) {return x<0 ? putchar(x) : x+44;}")
        .unwrap();
    run(dir, Command::new("clang").args(["-c", "-O2", mode, "main.c", "scale.c"]));
    run(dir, Command::new("clang").args(["-c", "-O2", "native.c"]));
    if thin { vec!["native.o", "main.o", "scale.o"] } else { vec!["main.o", "scale.o", "native.o"] }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Case {
    Direct,
    Archive,
    Alternate,
    Split,
}

fn capture(driver: &str, thin: bool, case: Case, frozen: &Path) -> String {
    let original = tempfile::tempdir().unwrap();
    let dir = original.path();
    let tool = |name| fs::canonicalize(std::env::var_os(name).unwrap()).unwrap();
    let shim = dir.join("shim");
    fs::create_dir(&shim).unwrap();
    let name = format!("ld.{driver}");
    let linker = dir.join(&name);
    symlink(tool("BALD_INTERNAL_TEST_LTO_LINKER"), &linker).unwrap();
    let wrapper = shim.join(name);
    fs::write(&wrapper, "#!/bin/sh\nexec \"$CAPTURE\" run \"$FROZEN\" \"$DRIVER\" \"$@\" >pin\n").unwrap();
    fs::set_permissions(&wrapper, fs::Permissions::from_mode(0o755)).unwrap();
    let mode = if thin { "-flto=thin" } else { "-flto=full" };
    let inputs = match case {
        Case::Direct => direct_inputs(dir, mode, thin),
        Case::Split => {
            archive_inputs(dir, mode, false);
            run(dir, Command::new("llvm-ar").args(["rcs", "libscale.a", "scale.o"]));
            run(dir, Command::new("llvm-ar").args(["rcs", "libadd.a", "add.o", "unused.o"]));
            vec!["main.o", "libscale.a", "libadd.a"]
        }
        Case::Archive | Case::Alternate => archive_inputs(dir, mode, case == Case::Alternate),
    };
    run(
        dir,
        Command::new("clang")
            .env("CAPTURE", tool("BALD_INTERNAL_TEST_LTO_CAPTURE"))
            .env("DRIVER", &linker)
            .env("FROZEN", frozen)
            .arg(format!("-fuse-ld={driver}"))
            .arg("-B")
            .arg(&shim)
            .args([mode, "-pie", "-Wl,--no-incremental,--no-fork,--save-temps,--build-id=0x1234abcd", "-o", "app"])
            .args(inputs),
    );
    let output = Command::new(dir.join("app")).output().unwrap();
    assert!(output.status.success());
    assert_eq!(output.stdout, if case == Case::Alternate { b"B" } else { b"A" });
    let pin = fs::read_to_string(dir.join("pin")).unwrap();
    original.close().unwrap();
    pin
}

#[test]
#[ignore = "requires Clang, LTO-enabled Bald, LLVMgold, glibc and the capture_lto example"]
fn archive_demand_crosses_only_forwards_to_an_unambiguous_provider() {
    for driver in ["bfd", "lld"] {
        for thin in [false, true] {
            let dir = tempfile::tempdir().unwrap();
            let frozen = dir.path().join("split");
            let pin = capture(driver, thin, Case::Split, &frozen);
            let (mut saved, extra) = replay_with(&frozen, pin.trim(), discover).unwrap();
            let result = validate(&saved, &extra).unwrap();
            assert_eq!((result.modules, result.resolutions, result.imports), (3, 6, thin.then_some(3)));
            let first = saved.invocation.inputs.iter().position(|f| f.path.ends_with("libscale.a")).unwrap();
            // The selected member keeps the same v3 table layout and
            // symbols, but belongs to another compiler generation.
            use bald_validate_bitcode::{Stage, read};
            let stage = if thin { Stage::Thin } else { Stage::Full };
            let producer = read(&saved.invocation.inputs[first - 1].bytes, stage).unwrap().producer.to_vec();
            let original = saved.invocation.inputs[first].bytes.clone();
            let at = original.windows(producer.len()).rposition(|s| s == producer).unwrap();
            std::sync::Arc::make_mut(&mut saved.invocation.inputs[first].bytes)[at + producer.len() - 1] ^= 1;
            assert!(
                matches!(validate(&saved,&extra),Err(Error::Unsupported(s)) if s.contains("mixed LLVM producers") && s.contains("libscale.a(scale.o") && s.contains("main.o"))
            );
            saved.invocation.inputs[first].bytes = original;
            saved.invocation.inputs.swap(first, first + 1);
            assert!(matches!(validate(&saved, &extra), Err(Error::Unsupported(s)) if s.contains("backwards")));
            saved.invocation.inputs[first].bytes = saved.invocation.inputs[first + 1].bytes.clone();
            assert!(matches!(validate(&saved, &extra), Err(Error::Unsupported(s)) if s.contains("ambiguous")));
        }
    }
}

fn check(driver: &str, thin: bool, archive: bool) {
    let snapshot = tempfile::tempdir().unwrap();
    let frozen = snapshot.path().join("frozen");
    let case = if archive { Case::Archive } else { Case::Direct };
    let pin = capture(driver, thin, case, &frozen);
    assert!(replay(&frozen, pin.trim()).is_err());
    let (mut saved, extra) = replay_with(&frozen, pin.trim(), discover).unwrap();
    let result = validate(&saved, &extra).unwrap();
    let expected = if archive { (3, 6, 3, thin.then_some(3)) } else { (2, 6, 2, thin.then_some(1)) };
    assert_eq!((result.modules, result.resolutions, result.prevailing, result.imports), expected);
    assert!(result.native.frames > 0 && result.native.dynamic_fields > 0);

    let reject = |bad: &[Vec<u8>], why: &str| {
        let result = validate(&saved, bad);
        assert!(matches!(&result,Err(Error::Contradiction(s)) if s.contains(why)), "{result:?}");
    };
    let decisions = String::from_utf8(extra[0].clone()).unwrap();
    let flag = if archive { (",scale,pl", ",scale,l") } else { ("scale.o,native,l", "scale.o,native,pl") };
    for (from, to) in [flag, ("main.o,putchar,", "main.o,putchar,l")] {
        let mut bad = extra.clone();
        bad[0] = decisions.replace(from, to).into_bytes();
        reject(&bad, "resolution");
    }
    if thin {
        let mut bad = extra.clone();
        bad.swap(1 + result.modules, 2 + result.modules);
        reject(&bad, "post-import module");
    }
    if archive {
        let mut bad = extra.clone();
        bad[0] = decisions.replace("scale.o", "unused.o").into_bytes();
        reject(&bad, "plugin module");
        bad[0] = format!("{decisions}lib.a(unused.o)\n-r=lib.a(unused.o),unused,pl\n").into_bytes();
        reject(&bad, "extra plugin resolution");
        // A second valid link keeps the importer but changes which member
        // defines add. Its executable prints B instead of A. Transplant the
        // complete result and all compiler evidence after both pins pass.
        let alternate = snapshot.path().join("alternate");
        let other_pin = capture(driver, thin, Case::Alternate, &alternate);
        let (other, mut bundle) = replay_with(&alternate, other_pin.trim(), discover).unwrap();
        let other_result = validate(&other, &bundle).unwrap();
        assert_eq!(other_result.resolutions, result.resolutions);
        assert!(saved.image != other.image);
        assert!(extra[1] != bundle[1], "the generated main object must differ");
        let main = saved.invocation.inputs.iter().position(|f| f.path.ends_with("main.o")).unwrap();
        assert!(saved.invocation.inputs[main].bytes == other.invocation.inputs[main].bytes);
        let first = std::mem::replace(&mut saved.image, other.image);
        let reject_substitution = |bundle: &[Vec<u8>], why: &str| {
            let err = validate(&saved, bundle).unwrap_err();
            assert!(matches!(&err,Error::Contradiction(s) if s.contains(why)), "{err}");
        };
        reject_substitution(&bundle, "expected plugin module");
        if thin {
            // Repair the transcript. The post-import module still comes
            // from the wrong provider, as do the native bytes it explains.
            bundle[0] = extra[0].clone();
            reject_substitution(&bundle, "wrong post-import module");
        }
        saved.image = first;
        // Alter an index entry for the *unselected* member. The member
        // bytes and all saved compiler output are still exactly the same.
        let index = saved.invocation.inputs.iter().position(|f| f.path.ends_with("lib.a")).unwrap();
        let data = &mut saved.invocation.inputs[index].bytes;
        let original = data.clone();
        // GNU32 index starts after the magic and one archive header.
        let field = 8 + 60 + 4 + 4 + 3;
        std::sync::Arc::make_mut(data)[field] ^= 2;
        assert!(matches!(validate(&saved,&extra),Err(Error::Unsupported(s)) if s.contains("archive index")));
        saved.invocation.inputs[index].bytes = original;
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
