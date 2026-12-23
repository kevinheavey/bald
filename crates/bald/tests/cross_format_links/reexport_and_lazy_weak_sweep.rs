use bald_test_support_drivers::{CheckedCommand, write_fixture};
use std::ffi::OsStr;
use std::path::{Path, PathBuf};
use std::process::Command;

use crate::support::run_program;
use bald_test_support_base::bald_executable;
use bald_test_support_base::elf_tools::available;
use bald_test_support_lld::{Flavor, reference_lld_path};
use bald_test_support_macho::tbd::Tbd;

/// A scratch directory, when clang, llvm-objdump and the reference `flavor`
/// exist.
fn setup(flavor: Flavor) -> Option<tempfile::TempDir> {
    for tool in ["clang", "llvm-objdump"] {
        if !available(tool) {
            eprintln!("skipping: {tool} not available");
            return None;
        }
    }
    if !reference_lld_path(flavor).exists() {
        eprintln!("skipping: reference LLD not available");
        return None;
    }
    Some(tempfile::tempdir().unwrap())
}

fn compile(dir: &Path, target: &str, name: &str, source: &str) -> PathBuf {
    let src = write_fixture(dir.join(format!("{name}.c")), source);
    let object = dir.join(format!("{name}.o"));
    Command::new("clang")
        .arg(format!("--target={target}"))
        .args(["-O1", "-c"])
        .input_output(&src, &object)
        .checked_output();
    object
}

/// The `[re-export]` lines of the export trie, as llvm-objdump prints them
/// (the source library is named from the entry's dylib ordinal).
fn reexports(image: &Path) -> Vec<String> {
    let output = Command::new("llvm-objdump").args(["--macho", "--exports-trie"]).arg(image).output().unwrap();
    String::from_utf8_lossy(&output.stdout)
        .lines()
        .filter(|line| line.contains("[re-export]"))
        .map(|line| line.trim().to_owned())
        .collect()
}

/// A name in `-exported_symbols_list` that only a linked dylib defines is
/// re-exported: the export trie carries a re-export entry whose payload is the
/// providing library's ordinal (1-based index of its `LC_LOAD_DYLIB`), which
/// dyld follows to find the definition. `-flat_namespace` changes how the
/// image's own imports bind (ordinal -2, flat lookup) but not that ordinal.
/// ld64.lld 23 writes `[re-export] _fwd (from libdep)` for `-dylib
/// -flat_namespace shim.o libdep.tbd -exported_symbols_list`, on arm64 and
/// x86_64 (and for `-bundle`).
#[test]
fn flat_namespace_reexport_names_its_dylib_ordinal() {
    let Some(dir) = setup(Flavor::Ld64Lld) else { return };
    let dir = dir.path();
    Tbd::new("/usr/lib/libSystem.B.dylib", "dyld_stub_binder")
        .version("1351")
        .write(dir.join("sdk/usr/lib/libSystem.tbd"));
    let dep = Tbd::new("/usr/lib/libdep.dylib", "_fwd").version("1").write(dir.join("libdep.tbd"));
    let list = write_fixture(dir.join("exports.txt"), "_fwd\n_run\n");
    let sdk = dir.join("sdk");
    let mut failures = Vec::new();
    for arch in ["arm64", "x86_64"] {
        let shim = compile(
            dir,
            &format!("{arch}-apple-macos11"),
            &format!("shim_{arch}"),
            "int fwd(int);\nint run(void) { return fwd(3); }\n",
        );
        let args = [
            OsStr::new("-arch"),
            OsStr::new(arch),
            OsStr::new("-platform_version"),
            OsStr::new("macos"),
            OsStr::new("11.0"),
            OsStr::new("13.0"),
            OsStr::new("-syslibroot"),
            sdk.as_os_str(),
            OsStr::new("-lSystem"),
            OsStr::new("-dylib"),
            OsStr::new("-install_name"),
            OsStr::new("/usr/lib/libshim.dylib"),
            OsStr::new("-flat_namespace"),
            shim.as_os_str(),
            dep.as_os_str(),
            OsStr::new("-exported_symbols_list"),
            list.as_os_str(),
        ];
        let reference = dir.join(format!("ref_{arch}.dylib"));
        let output = run_program(&reference_lld_path(Flavor::Ld64Lld), &args, &reference);
        assert!(output.status.success(), "ld64.lld: {}", String::from_utf8_lossy(&output.stderr));
        let expected = ["[re-export] _fwd (from libdep)"];
        assert_eq!(reexports(&reference), expected, "{arch}: reference re-exports");
        let ours = dir.join(format!("bald_{arch}.dylib"));
        let output = run_program(&bald_executable(), &args, &ours);
        assert!(output.status.success(), "bald: {}", String::from_utf8_lossy(&output.stderr));
        let got = reexports(&ours);
        if got != expected {
            failures.push(format!("{arch}: {got:?}"));
        }
    }
    assert!(
        failures.is_empty(),
        "under -flat_namespace the re-export of `_fwd` must still name libdep's load-command ordinal \
         (ld64.lld 23: `(from libdep)`); bald: {failures:?}"
    );
}

/// Public libraries that re-export one another: each is read once, not once
/// per library that leads to it, which would take minutes here. An import
/// still binds to the library that defines it.
#[test]
fn densely_reexported_public_libraries_link_quickly() {
    const LIBRARIES: usize = 250;
    let Some(dir) = setup(Flavor::Ld64Lld) else { return };
    let dir = dir.path();
    let sdk = dir.join("sdk");
    let install = |index: usize| format!("/usr/lib/libz{index}.dylib");
    for index in 0..LIBRARIES {
        let others: Vec<String> = (0..LIBRARIES).filter(|&other| other != index).map(install).collect();
        Tbd::new(&install(index), &format!("_z{index}"))
            .head(&format!(
                "reexported-libraries:\n  - targets: [ arm64-macos, x86_64-macos ]\n    libraries: [ {} ]\n",
                others.join(", ")
            ))
            .write(sdk.join(format!("usr/lib/libz{index}.tbd")));
    }
    let object = compile(dir, "arm64-apple-macos13", "dense", "int z249(void);\nint run(void) { return z249(); }\n");
    let args = [
        OsStr::new("-arch"),
        OsStr::new("arm64"),
        OsStr::new("-platform_version"),
        OsStr::new("macos"),
        OsStr::new("13.0"),
        OsStr::new("13.0"),
        OsStr::new("-syslibroot"),
        sdk.as_os_str(),
        OsStr::new("-dylib"),
        OsStr::new("-install_name"),
        OsStr::new("/usr/lib/libdense.dylib"),
        object.as_os_str(),
        OsStr::new("-lz0"),
    ];
    let binds = |linker: &Path, output: &Path| {
        let run = run_program(linker, &args, output);
        assert!(run.status.success(), "{}: {}", linker.display(), String::from_utf8_lossy(&run.stderr));
        let dump = Command::new("llvm-objdump").args(["--macho", "--dyld-info"]).arg(output).output().unwrap();
        let dump = String::from_utf8_lossy(&dump.stdout).into_owned();
        dump.lines().filter(|line| line.contains("_z249")).map(|line| line.contains(" libz249 ")).collect::<Vec<_>>()
    };
    assert_eq!(binds(&reference_lld_path(Flavor::Ld64Lld), &dir.join("reference.dylib")), [true]);
    assert_eq!(binds(&bald_executable(), &dir.join("bald.dylib")), [true]);
}
