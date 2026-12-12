//! Check glibc loader command modes and path searches with Bald-linked inputs.
#![cfg(all(target_os = "linux", target_arch = "x86_64", target_env = "gnu"))]

use bald_test_support_base::elf_core::TestDir;
use bald_test_support_base::elf_libc::glibc_static_available;
use bald_test_support_base::elf_tools::readelf_stdout;
use bald_test_support_drivers::CheckedCommand;
use bald_test_support_dynamic::driver::with_bald;
use bald_test_support_host_tools::skip_unless;
use std::collections::{BTreeMap, BTreeSet};
use std::os::unix::fs::symlink;
use std::path::{Path, PathBuf};
use std::process::Command;

fn link(t: &TestDir, name: &str, objects: &[&Path], flags: &[&str]) -> PathBuf {
    let target = t.path(name);
    with_bald("cc", t)
        .arg("-Wl,--no-as-needed")
        .args(objects)
        .args(flags)
        .output_file(&target)
        .checked_as(&format!("link loader fixture {name}"));
    target
}

fn program(t: &mut TestDir, source: &str, inputs: &[&Path], flags: &[&str]) -> PathBuf {
    let main = t.obj("main.c", source, &["-fPIE"]);
    let objects = std::iter::once(main.as_path()).chain(inputs.iter().copied()).collect::<Vec<_>>();
    let args = ["-pie", "-ldl"].into_iter().chain(flags.iter().copied()).collect::<Vec<_>>();
    link(t, "program", &objects, &args)
}

fn library(t: &mut TestDir, file: &str, soname: &str, source: &str, inputs: &[&Path]) -> PathBuf {
    let obj = t.obj(&format!("{soname}.c"), source, &["-fPIC"]);
    let objects = std::iter::once(obj.as_path()).chain(inputs.iter().copied()).collect::<Vec<_>>();
    link(t, file, &objects, &["-shared", &format!("-Wl,-soname,{soname}")])
}

fn interpreter(image: &Path) -> PathBuf {
    let headers = readelf_stdout(&["-Wl"], image);
    headers
        .lines()
        .find_map(|line| line.trim().strip_prefix("[Requesting program interpreter: ")?.strip_suffix(']'))
        .map(PathBuf::from)
        .unwrap_or_else(|| panic!("PT_INTERP missing: {headers}"))
}

fn loader(t: &mut TestDir) -> PathBuf {
    interpreter(&program(t, "int main(void) {return 0;}", &[], &[]))
}

fn command(loader: &Path) -> Command {
    let mut cmd = Command::new(loader);
    cmd.env_clear().env("LC_ALL", "C");
    cmd
}

fn missing_executable(dash_dash: bool) {
    let mut t = TestDir::new();
    let loader = loader(&mut t);
    let mut cmd = command(&loader);
    cmd.current_dir(t.dir.path()).arg("--inhibit-cache");
    let name = if dash_dash {
        cmd.arg("--");
        "--program-does-not-exist"
    } else {
        "program-does-not-exist"
    };
    let out = cmd.arg(name).output().unwrap();
    assert_eq!(out.status.code(), Some(127));
    assert!(out.stdout.is_empty());
    assert_eq!(
        out.stderr,
        format!("{name}: error while loading shared libraries: {name}: cannot open shared object file\n").as_bytes()
    );
}

#[test]
fn tst_rtld_does_not_exist() {
    missing_executable(false);
}

#[test]
fn tst_rtld_dash_dash() {
    // glibc 2.41 behaviour: a GNU ld 2.44 link fails it alike on glibc 2.39.
    skip_unless!(bald_test_support_dynamic::loader_probe::glibc_at_least(2, 41));
    missing_executable(true);
}

#[test]
fn tst_rtld_help() {
    let mut t = TestDir::new();
    let loader = loader(&mut t);
    let output = command(&loader).arg("--help").checked_as("show loader help");
    let stdout = String::from_utf8(output.stdout).unwrap();
    assert!(
        stdout.starts_with("Usage:") && stdout.contains("--library-path") && stdout.contains("--argv0"),
        "{stdout}"
    );
}

#[test]
fn tst_rtld_load_self() {
    let mut t = TestDir::new();
    let loader = loader(&mut t);
    let normal = command(&loader).arg(&loader).output().unwrap();
    assert!(normal.status.code().is_some_and(|status| status <= 127), "{normal:?}");
    command(&loader).arg("--list").arg(&loader).checked_as("list the loader's dependencies");
    let verify = command(&loader).arg("--verify").arg(&loader).output().unwrap();
    assert_eq!(verify.status.code(), Some(2), "{verify:?}");
    command(&loader).env("LD_TRACE_LOADED_OBJECTS", "1").arg(&loader).checked_as("trace the loader itself");
}

fn diagnostic_key(key: &str) -> bool {
    key.split('.').all(|component| {
        let (name, index) =
            if let Some((name, index)) = component.split_once('[') { (name, Some(index)) } else { (component, None) };
        !name.is_empty()
            && name.bytes().all(|byte| byte.is_ascii_alphanumeric() || byte == b'_')
            && index.is_none_or(|index| {
                index
                    .strip_prefix("0x")
                    .and_then(|index| index.strip_suffix(']'))
                    .is_some_and(|index| u64::from_str_radix(index, 16).is_ok())
            })
    })
}

#[test]
fn tst_rtld_list_diagnostics() {
    let mut t = TestDir::new();
    let loader = loader(&mut t);
    let output = command(&loader).arg("--list-diagnostics").checked_as("list loader diagnostics");
    let stdout = String::from_utf8(output.stdout).unwrap();
    let mut keys = BTreeSet::new();
    for line in stdout.lines() {
        let (key, value) = line.split_once('=').unwrap_or_else(|| panic!("missing diagnostic value: {line}"));
        assert!(diagnostic_key(key) && keys.insert(key), "invalid or duplicate diagnostic key: {key}");
        assert!(
            (value.starts_with('"') && value.ends_with('"') && value.len() >= 2)
                || value.strip_prefix("0x").is_some_and(|value| u64::from_str_radix(value, 16).is_ok()),
            "invalid value for {key}"
        );
    }
    for name in ["version.version", "dl_platform", "dl_pagesize"] {
        assert!(keys.contains(name), "{name} missing from loader diagnostics");
    }
}

#[test]
fn list_tunables() {
    // glibc 2.41 behaviour: a GNU ld 2.44 link fails it alike on glibc 2.39.
    skip_unless!(bald_test_support_dynamic::loader_probe::glibc_at_least(2, 41));
    let mut t = TestDir::new();
    let loader = loader(&mut t);
    let output = command(&loader).arg("--list-tunables").checked_as("list loader tunables and bounds");
    let stdout = String::from_utf8(output.stdout).unwrap();
    let entries = stdout
        .lines()
        .filter(|line| line.starts_with("glibc.rtld.") || line.starts_with("glibc.malloc."))
        .map(|line| line.replace("0xffffffffffffffff", "0x[f]+").replace("0xffffffff", "0x[f]+"))
        .collect::<BTreeSet<_>>();
    let actual = entries.iter().map(String::as_str).collect::<Vec<_>>().join("\n");
    assert_eq!(actual, include_str!("fixtures/glibc/rtld_tunables.txt").trim_end());
}

fn trace_libraries(visible: usize) {
    let mut t = TestDir::new();
    let loader = loader(&mut t);
    let dirs = (1..=5)
        .map(|n| {
            let dir = t.path(&format!("libtracemod{n}"));
            std::fs::create_dir(&dir).unwrap();
            dir
        })
        .collect::<Vec<_>>();
    let libs = (1..=5).map(|n| format!("libtracemod{n}.so")).collect::<Vec<_>>();
    let d4 = library(&mut t, "libtracemod4/libtracemod4.so", &libs[3], "", &[]);
    let d5 = library(&mut t, "libtracemod5/libtracemod5.so", &libs[4], "", &[]);
    let d2 = library(&mut t, "libtracemod2/libtracemod2.so", &libs[1], "", &[&d4, &d5]);
    let d3 = library(&mut t, "libtracemod3/libtracemod3.so", &libs[2], "", &[]);
    let d1 = library(&mut t, "libtracemod1/libtracemod1.so", &libs[0], "", &[&d2, &d3]);
    let path =
        std::env::join_paths(std::iter::once(t.dir.path()).chain(dirs[1..=visible].iter().map(PathBuf::as_path)));
    let out = command(&loader)
        .env("LD_TRACE_LOADED_OBJECTS", "1")
        .arg("--library-path")
        .arg(path.unwrap())
        .arg(d1)
        .checked_as("trace partly visible dependency graph");
    let text = String::from_utf8(out.stdout).unwrap();
    let observed = text.lines().filter_map(|line| line.trim().split_once(" => ")).collect::<BTreeMap<_, _>>();
    assert!(observed.contains_key("libc.so.6"), "{text}");
    assert!(text.lines().any(|line| line.contains("ld-linux")), "{text}");
    let expected_count = if visible == 0 { 2 } else { 4 };
    assert_eq!(observed.keys().filter(|name| name.starts_with("libtracemod")).count(), expected_count, "{text}");
    for (offset, lib) in libs[1..=expected_count].iter().enumerate() {
        assert_eq!(observed[lib.as_str()] != "not found", offset < visible, "{text}");
    }
}

macro_rules! trace_cases {
    ($($name:ident: $visible:literal;)*) => {
        $(
            #[test]
            fn $name() {
                trace_libraries($visible);
            }
        )*
    };
}

trace_cases! {
    tst_trace1: 0;
    tst_trace2: 1;
    tst_trace3: 2;
    tst_trace4: 3;
    tst_trace5: 4;
}

fn preload(use_option: bool) {
    let mut t = TestDir::new();
    let start = library(&mut t, "base.so", "base.so", "int preload_value(int n) {return n;}", &[]);
    let exe = program(
        &mut t,
        "#include <stdio.h>\nint preload_value(int); int main(void) {printf(\"%d\\n\", preload_value(42));}",
        &[&start],
        &[],
    );
    let objects = (1..=5)
        .map(|index| {
            let name = format!("preload-{index}.so");
            library(
                &mut t,
                &name,
                &name,
                r#"
#define _GNU_SOURCE
#include <dlfcn.h>
int preload_value(int n) {
    int (*next)(int) = dlsym(RTLD_NEXT, "preload_value");
    return next ? next(n) + 10 : -1000;
}
"#,
                &[],
            )
        })
        .collect::<Vec<_>>();
    let paths = std::env::join_paths(&objects).unwrap();
    let loader = interpreter(&exe);
    let mut cmd = command(&loader);
    cmd.arg("--library-path").arg(t.dir.path());
    if use_option {
        cmd.arg("--preload").arg(paths);
    } else {
        cmd.env("LD_PRELOAD", paths);
    }
    let out = cmd.arg(exe).checked_as("call through five preload layers");
    assert_eq!(out.stdout, b"92\n");
}

#[test]
fn tst_rtld_preload() {
    preload(true);
}

#[test]
fn preloadtest() {
    preload(false);
}

#[test]
fn tst_origin() {
    let mut t = TestDir::new();
    std::fs::create_dir(t.path("sub")).unwrap();
    let dso = library(&mut t, "sub/origin.so", "origin.so", "int value(void) {return 42;}", &[]);
    let exe = program(
        &mut t,
        "#include <stdio.h>\nint value(void); int main(void) {printf(\"%d\\n\", value());}",
        &[&dso],
        &["-Wl,-rpath,$ORIGIN"],
    );
    let loader = interpreter(&exe);
    let target = t.path("sub/program");
    std::fs::rename(&exe, &target).unwrap();
    symlink("sub/program", &exe).unwrap();
    let direct = command(&loader).arg(&target).checked_as("check executable-relative ORIGIN");
    assert_eq!(direct.stdout, b"42\n");

    // The host loader may predate glibc's symlink fix. Establish the host
    // behavior with a GNU ld link of the same executable before comparison.
    let reference = t.path("sub/reference");
    Command::new("cc")
        .args(["-fuse-ld=bfd", "-pie", "-Wl,-rpath,$ORIGIN"])
        .arg(t.path("main.o"))
        .input_output(&dso, &reference)
        .checked_as("link the ORIGIN reference executable");
    symlink("sub/reference", t.path("reference")).unwrap();
    let reference = command(&loader).current_dir(t.dir.path()).arg("./reference").output().unwrap();
    let actual = command(&loader).current_dir(t.dir.path()).arg("./program").output().unwrap();
    assert_eq!(actual.status.code(), reference.status.code(), "{actual:?} {reference:?}");
    if reference.status.success() {
        assert_eq!(reference.stdout, b"42\n");
        assert_eq!(actual.stdout, reference.stdout);
    } else {
        assert_eq!(reference.status.code(), Some(127), "{reference:?}");
        let error = String::from_utf8(actual.stderr).unwrap();
        assert!(error.contains("origin.so: cannot open shared object file"), "{error}");
    }
    let trace = command(&loader)
        .current_dir(t.dir.path())
        .env("LD_TRACE_LOADED_OBJECTS", "1")
        .arg("./program")
        .checked_as("trace ORIGIN dependencies through a symlink");
    let list = String::from_utf8(trace.stdout).unwrap();
    assert_eq!(list.contains("/sub/origin.so"), reference.status.success(), "{list}");
    assert_eq!(list.contains("origin.so => not found"), !reference.status.success(), "{list}");
}

#[test]
fn tst_non_directory_path() {
    let mut t = TestDir::new();
    std::fs::create_dir(t.path("valid")).unwrap();
    let library = library(&mut t, "valid/path.so", "path.so", "int value(void) {return 42;}", &[]);
    let exe = program(
        &mut t,
        "#include <stdio.h>\nint value(void); int main(void) {printf(\"%d\\n\", value());}",
        &[&library],
        &[],
    );
    let loader = interpreter(&exe);
    let valid = t.path("valid").to_string_lossy().into_owned();
    let invalid = t.path("absent").to_string_lossy().into_owned();
    let file = exe.to_string_lossy().into_owned();
    for search in [
        format!("{invalid}:{valid}"),
        format!("{file}:{valid}"),
        "absent::valid".to_owned(),
        "program:valid".to_owned(),
        "absent:program:valid".to_owned(),
    ] {
        let out = command(&loader)
            .current_dir(t.dir.path())
            .args(["--inhibit-cache", "--library-path", &search])
            .arg(&exe)
            .checked_as(&format!("load with non-directory path entries ({search})"));
        assert_eq!(out.stdout, b"42\n");
    }
}

#[test]
fn tst_pathopt() {
    let mut t = TestDir::new();
    let dso = library(&mut t, "pathopt.so", "pathopt.so", "int in_renamed(int n) {return n-10;}", &[]);
    std::fs::create_dir(t.path("for-renamed")).unwrap();
    std::fs::copy(dso, t.path("for-renamed/renamed.so")).unwrap();
    let exe = program(
        &mut t,
        r#"
#include <dlfcn.h>
#include <stdio.h>
int main(void) {
    void *h = dlopen("renamed.so", RTLD_LAZY);
    if (!h) return 1;
    int (*f)(int) = dlsym(h, "in_renamed");
    if (!f) return 2;
    printf("%d\n", f(10));
    return dlclose(h);
}
"#,
        &[],
        &[],
    );
    let loader = interpreter(&exe);
    let paths = std::env::join_paths([t.path("will-be-empty"), t.path("for-renamed"), t.path(".")]).unwrap();
    let out =
        command(&loader).env("LD_LIBRARY_PATH", paths).arg(exe).checked_as("find a renamed DSO in the search path");
    assert_eq!(out.stdout, b"0\n");
}

#[test]
fn tst_rtld_run_static() {
    skip_unless!(
        glibc_static_available(),
        "skipping static loader invocation: static glibc development files unavailable"
    );
    let mut t = TestDir::new();
    let loader = loader(&mut t);
    let object = t.obj(
        "static.c",
        r#"
#include <stdio.h>
#include <string.h>
int main(int argc, char **argv) {
    if (argc != 2 || strcmp(argv[1], "--help")) return 1;
    const char *last = strrchr(argv[0], '/');
    printf("Usage: %s [OPTION...]\n", last ? last+1 : argv[0]);
}
"#,
        &["-fno-pie"],
    );
    let exe = link(&t, "static-tool", &[&object], &["-static", "-no-pie"]);
    let normal = command(&loader).arg(&exe).arg("--help").checked_as("run static tool under the loader");
    assert_eq!(normal.stdout, b"Usage: static-tool [OPTION...]\n");
    let override_name = command(&loader)
        .args(["--argv0", "alias"])
        .arg(exe)
        .arg("--help")
        .checked_as("override argv[0] of static tool under the loader");
    assert_eq!(override_name.stdout, b"Usage: alias [OPTION...]\n");
}
