use bald_debug_probe::{SAMPLE, object_debug_info, sample, sample_gcc_lto, sample_patchable, startup_object};
use std::path::{Path, PathBuf};
use std::process::Command;

/// A small function compiled by clang for `target`, with `flags`; `None`
/// without a clang that targets it.
fn object(dir: &Path, name: &str, target: &str, flags: &[&str]) -> Option<PathBuf> {
    compiled(dir, name, "int value(int x) { return x + 1; }\n", target, flags)
}

fn compiled(dir: &Path, name: &str, text: &str, target: &str, flags: &[&str]) -> Option<PathBuf> {
    let source = dir.join(format!("{name}.c"));
    std::fs::write(&source, text).unwrap();
    let output = dir.join(format!("{name}.o"));
    let status = Command::new("clang")
        .args(["-c", "-O1", &format!("--target={target}")])
        .args(flags)
        .arg(&source)
        .arg("-o")
        .arg(&output)
        .stderr(std::process::Stdio::null())
        .status()
        .ok()?;
    status.success().then_some(output)
}

fn probe(path: &Path) -> Option<bool> {
    object_debug_info(&mut std::fs::File::open(path).unwrap())
}

#[test]
fn every_object_format_reports_its_debug_information() {
    let dir = tempfile::tempdir().unwrap();
    let mut checked = 0;
    for (target, debug) in [
        ("x86_64-linux-gnu", "-g"),
        ("i686-linux-gnu", "-g"),
        ("powerpc64-linux-gnu", "-g"),
        ("aarch64-linux-gnu", "-gz"),
        ("arm64-apple-macos11", "-g"),
        ("x86_64-w64-mingw32", "-g"),
        ("x86_64-pc-windows-msvc", "-gcodeview"),
        ("wasm32-unknown-unknown", "-g"),
        ("wasm64-unknown-unknown", "-g"),
    ] {
        let name = target.replace('-', "_");
        let (Some(with), Some(without)) = (
            object(dir.path(), &format!("{name}_g"), target, &["-g", debug]),
            object(dir.path(), &name, target, &["-g0"]),
        ) else {
            eprintln!("skipping: {target}: no clang for it");
            continue;
        };
        assert_eq!(probe(&with), Some(true), "{target}");
        assert_eq!(probe(&without), Some(false), "{target}");
        checked += 1;
    }
    if checked == 0 {
        eprintln!("skipping: clang not found");
    }
}

#[test]
fn other_files_have_no_answer() {
    let dir = tempfile::tempdir().unwrap();
    for (name, bytes) in [("empty", &b""[..]), ("text", b"GROUP ( libc.so.6 )\n"), ("archive", b"!<arch>\n")] {
        let path = dir.path().join(name);
        std::fs::write(&path, bytes).unwrap();
        assert_eq!(probe(&path), None, "{name}");
    }
    // A truncated object's headers point past its end.
    if let Some(object) = object(dir.path(), "whole", "x86_64-linux-gnu", &["-g"]) {
        let bytes = std::fs::read(&object).unwrap();
        let cut = dir.path().join("cut.o");
        std::fs::write(&cut, &bytes[..bytes.len() / 2]).unwrap();
        assert_eq!(probe(&cut), None);
    }
}

#[test]
fn startup_objects_are_recognised_by_name() {
    for name in ["crt1.o", "Scrt1.o", "rcrt1.o", "gcrt1.o", "crti.o", "crtn.o", "crtbeginS.o", "crtend.o"] {
        assert!(startup_object(Path::new(&format!("/usr/lib/{name}"))), "{name}");
    }
    for name in [
        "crt2.o",
        "crt2u.o",
        "crt1u.o",
        "gcrt2.o",
        "dllcrt2.o",
        "clang_rt.crtbegin.o",
        "clang_rt.crtend-x86_64.o",
        "crtfastmath.o",
        "crt1-command.o",
        "crt1-reactor.o",
        "crt1_proxy_main.o",
        "crt1_reactor.o",
        "crtbegin-mt.o",
    ] {
        assert!(startup_object(Path::new(name)), "{name}");
    }
    for name in ["main.o", "crt1.c", "crtc.o", "crt_parser.o", "concrete.o", "crt.c.o", "clang_rt.builtins.o"] {
        assert!(!startup_object(Path::new(name)), "{name}");
    }
}

#[test]
fn a_sample_answers_for_the_first_objects_only() {
    let dir = tempfile::tempdir().unwrap();
    let (Some(debug), Some(release)) = (
        object(dir.path(), "debug", "x86_64-linux-gnu", &["-g"]),
        object(dir.path(), "release", "x86_64-linux-gnu", &[]),
    ) else {
        eprintln!("skipping: clang not found");
        return;
    };
    let missing = dir.path().join("missing.o");
    let crt = dir.path().join("crt1.o");
    std::fs::copy(&debug, &crt).unwrap();
    // Startup objects and unreadable files are passed over.
    assert_eq!(sample([crt.as_path(), missing.as_path(), release.as_path()]), Some(false));
    assert_eq!(sample([crt.as_path(), release.as_path(), debug.as_path()]), Some(true));
    assert_eq!(sample([crt.as_path(), missing.as_path()]), None);
    assert_eq!(sample(std::iter::empty()), None);
    // Files named as archives are not opened; other `.lo` files are.
    for name in ["libx.a", "libx.rlib", "libx.lo", "x.lo"] {
        let path = dir.path().join(name);
        std::fs::copy(&debug, &path).unwrap();
        assert_eq!(sample([path.as_path()]), (name == "x.lo").then_some(true), "{name}");
    }
    // An object with debug information after the sample is not read.
    let mut paths = vec![release.as_path(); SAMPLE];
    paths.push(debug.as_path());
    assert_eq!(sample(paths), Some(false));
}

/// Objects with too many sections to read whole: their last sections still
/// show their debug information.
#[test]
fn many_sections_are_read_from_the_end() {
    let dir = tempfile::tempdir().unwrap();
    // Enough functions, each in its own section, for an ELF name table and
    // a COFF section table over the whole-read limit.
    let text: String = (0..2500)
        .map(|n| format!("int a_function_with_a_long_enough_name_{n}(int x) {{ return x * {n}; }}\n"))
        .collect();
    for (target, debug) in
        [("x86_64-linux-gnu", "-g"), ("x86_64-w64-mingw32", "-g"), ("x86_64-pc-windows-msvc", "-gcodeview")]
    {
        let name = target.replace('-', "_");
        let flags = ["-ffunction-sections"];
        let (Some(with), Some(without)) = (
            compiled(dir.path(), &format!("{name}_g"), &text, target, &[&flags[..], &["-g", debug]].concat()),
            compiled(dir.path(), &name, &text, target, &["-ffunction-sections", "-g0"]),
        ) else {
            eprintln!("skipping: {target}: no clang for it");
            continue;
        };
        assert!(std::fs::metadata(&without).unwrap().len() > 2 * (64 << 10), "{target}");
        assert_eq!(probe(&with), Some(true), "{target}");
        assert_eq!(probe(&without), Some(false), "{target}");
    }
}

/// LTO objects: bare bitcode, and the wrapper Darwin targets use.
#[test]
fn bitcode_reports_its_debug_information() {
    let dir = tempfile::tempdir().unwrap();
    for target in ["x86_64-linux-gnu", "wasm32-unknown-unknown", "arm64-apple-macos11"] {
        for lto in ["-flto", "-flto=thin"] {
            let name = format!("{}{}", target.replace('-', "_"), lto.len());
            let (Some(with), Some(lines), Some(without)) = (
                object(dir.path(), &format!("{name}_g"), target, &[lto, "-g"]),
                object(dir.path(), &format!("{name}_lines"), target, &[lto, "-gline-tables-only"]),
                object(dir.path(), &name, target, &[lto, "-g0"]),
            ) else {
                eprintln!("skipping: {target}: no clang for it");
                continue;
            };
            assert_eq!(probe(&with), Some(true), "{target} {lto}");
            assert_eq!(probe(&lines), Some(true), "{target} {lto}");
            assert_eq!(probe(&without), Some(false), "{target} {lto}");
        }
    }
}

/// A linker script given as an input stands for the objects its `INPUT`
/// and `GROUP` commands name, beside it or in the working directory.
#[test]
fn a_script_input_samples_the_objects_it_names() {
    let dir = tempfile::tempdir().unwrap();
    let (Some(debug), Some(_)) = (
        object(dir.path(), "debug", "x86_64-linux-gnu", &["-g"]),
        object(dir.path(), "release", "x86_64-linux-gnu", &[]),
    ) else {
        eprintln!("skipping: clang not found");
        return;
    };
    let script = |name: &str, text: &str| {
        let path = dir.path().join(name);
        std::fs::write(&path, text).unwrap();
        path
    };
    let release = script("release.ld", "/* objects */ INPUT(release.o -lc =/x.o)\n");
    let group = script("group.ld", "GROUP ( \"release.o\" AS_NEEDED ( missing.so ) )\n");
    let nested = script("nested.ld", "INPUT(group.ld)\n# then\nGROUP(debug.o)\n");
    let empty = script("empty.ld", "INPUT(missing.o)\nSECTIONS { .text : { *(.text) } }\n");
    assert_eq!(sample([release.as_path()]), Some(false));
    assert_eq!(sample([group.as_path()]), Some(false));
    assert_eq!(sample([nested.as_path()]), Some(true));
    assert_eq!(sample([empty.as_path()]), None);
    // A script naming itself ends at the depth limit.
    let cycle = script("cycle.ld", "INPUT(cycle.ld)\n");
    assert_eq!(sample([cycle.as_path(), debug.as_path()]), Some(true));
    assert_eq!(sample([cycle.as_path()]), None);
}

#[test]
fn device_debug_info_is_preserved_without_requesting_incremental_padding() {
    let dir = tempfile::tempdir().unwrap();
    let Some(path) = object(dir.path(), "kernel", "x86_64-linux-gnu", &["-g"]) else {
        eprintln!("skipping: needs clang");
        return;
    };
    let mut image = std::fs::read(&path).unwrap();
    image[18..20].copy_from_slice(&bald_elf_types::EM_AMDGPU.to_le_bytes());
    std::fs::write(&path, image).unwrap();
    assert_eq!(probe(&path), Some(true));
    assert_eq!(sample([path.as_path()]), Some(false));
}

/// GCC's LTO code is found alone and beside machine code, with debug information or not.
#[test]
fn gcc_lto_code_is_told_from_machine_code() {
    let dir = tempfile::tempdir().unwrap();
    let source = dir.path().join("a.c");
    std::fs::write(&source, "int value(int x) { return x + 1; }\n").unwrap();
    let kinds = [
        ("plain", &["-g"][..], false),
        ("slim", &["-g", "-flto"], true),
        ("fat", &["-g", "-flto", "-ffat-lto-objects"], true),
        ("bare", &["-flto"], true),
    ];
    for (name, flags, lto) in kinds {
        let output = dir.path().join(format!("{name}.obj"));
        let mut gcc = Command::new("x86_64-w64-mingw32-gcc");
        let built = gcc.args(["-O2", "-c"]).args(flags).arg(&source).arg("-o").arg(&output).status();
        if !built.is_ok_and(|status| status.success()) {
            eprintln!("skipping: no MinGW GCC with LTO");
            break;
        }
        assert_eq!(sample_gcc_lto([output.as_path()]), Some(lto), "MinGW {name}");
    }
    for (name, flags, lto) in kinds {
        let output = dir.path().join(format!("{name}.o"));
        let built = Command::new("gcc").args(["-O2", "-c"]).args(flags).arg(&source).arg("-o").arg(&output).status();
        // Apple's gcc is clang, whose LTO objects are bitcode.
        if !built.is_ok_and(|status| status.success()) || cfg!(target_vendor = "apple") {
            eprintln!("skipping: no GCC with LTO");
            return;
        }
        assert_eq!(sample_gcc_lto([output.as_path()]), Some(lto), "{name}");
    }
    let made = dir.path().join("ccAbCdEf.ltrans0.ltrans.o");
    std::fs::copy(dir.path().join("plain.o"), &made).unwrap();
    assert_eq!(sample_gcc_lto([dir.path().join("plain.o").as_path(), &made]), Some(true));
    // The first member of an archive answers for it, long names and all.
    let plain = dir.path().join("plain.o");
    for (name, lto) in [("plain", false), ("slim", true)] {
        let (long, archive) =
            (dir.path().join(format!("{name}-of-a-long-name.o")), dir.path().join(format!("{name}.a")));
        std::fs::copy(dir.path().join(format!("{name}.o")), &long).unwrap();
        let built = Command::new("gcc-ar").arg("rcs").arg(&archive).args([&long, &plain]).status();
        assert!(built.unwrap().success());
        assert_eq!(sample_gcc_lto([archive.as_path()]), Some(lto), "{name}");
        assert_eq!(sample_gcc_lto([plain.as_path(), &archive]), Some(lto), "{name}");
    }
    let text = dir.path().join("text.o");
    std::fs::write(&text, "no object").unwrap();
    assert_eq!(sample_gcc_lto([text.as_path()]), None);
}

#[test]
fn objects_that_always_take_a_full_link_are_told() {
    let dir = tempfile::tempdir().unwrap();
    let text = "int data[4] = {1}; int zeros[4];\nint value(int x) { return data[x & 3] + zeros[x & 3]; }\n";
    let mut objects = Vec::new();
    for (name, flags, patchable) in [
        ("plain", &["-g", "-fno-common"][..], true),
        ("common", &["-g", "-fcommon"], false),
        ("address", &["-g", "-fno-common", "-fsanitize=address"], false),
        ("thread", &["-g", "-fno-common", "-fsanitize=thread"], true),
        ("mapped", &["-g", "-fno-common", "-fprofile-instr-generate", "-fcoverage-mapping"], false),
    ] {
        let Some(object) = compiled(dir.path(), name, text, "x86_64-linux-gnu", flags) else {
            eprintln!("skipping: {name}: clang not found");
            return;
        };
        assert_eq!(sample_patchable([object.as_path()]), Some(patchable), "{name}");
        objects.push(object);
    }
    // One object that can be patched is enough.
    assert_eq!(sample_patchable([objects[1].as_path(), &objects[2]]), Some(false));
    assert_eq!(sample_patchable([objects[1].as_path(), &objects[0]]), Some(true));
    assert_eq!(sample_patchable([dir.path()]), None);
    // A damaged table says nothing against it.
    let mut bytes = std::fs::read(&objects[1]).unwrap();
    bytes.truncate(bytes.len() - 64);
    std::fs::write(&objects[1], bytes).unwrap();
    assert_ne!(sample_patchable([objects[1].as_path()]), Some(false));
}
