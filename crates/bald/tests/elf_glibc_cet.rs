//! glibc x86 CET compatibility, feature reporting, and ELF property checks.
#![cfg(all(target_os = "linux", target_arch = "x86_64", target_env = "gnu"))]

use bald_test_support_base::elf_core::{TestDir, output_ok};
use bald_test_support_base::elf_libc::glibc_static_available;
use bald_test_support_base::elf_tools::readelf_stdout;
use bald_test_support_dynamic::driver::with_bald;
use std::path::{Path, PathBuf};
use std::process::Command;

#[derive(Clone, Copy)]
enum Cet {
    Legacy,
    Branch,
    Full,
}

impl Cet {
    fn cc(self) -> &'static str {
        match self {
            Self::Legacy => "-fcf-protection=none",
            Self::Branch => "-fcf-protection=branch",
            Self::Full => "-fcf-protection=full",
        }
    }

    fn ld(self) -> &'static [&'static str] {
        match self {
            Self::Legacy => &[],
            Self::Branch => &["-Wl,-z,ibt"],
            Self::Full => &["-Wl,-z,ibt,-z,shstk"],
        }
    }
}

fn link(t: &TestDir, name: &str, inputs: &[&Path], cet: Cet, flags: &[&str]) -> PathBuf {
    let image = t.path(name);
    output_ok(
        with_bald("cc", t).args(inputs).args(flags).args(cet.ld()).arg("-o").arg(&image),
        &format!("link CET fixture {name}"),
    );
    image
}

fn dso(t: &mut TestDir, name: &str, source: &str, cet: Cet, dep: Option<&Path>, pinned: bool) -> PathBuf {
    let object = t.obj(&format!("{name}.c"), source, &["-fPIC", cet.cc()]);
    let inputs = std::iter::once(object.as_path()).chain(dep).collect::<Vec<_>>();
    let soname = format!("-Wl,-soname,{name}");
    let mut flags = vec!["-shared", "-Wl,-rpath,$ORIGIN", soname.as_str()];
    if pinned {
        flags.push("-Wl,-z,nodelete");
    }
    let so = link(t, name, &inputs, cet, &flags);
    let notes = readelf_stdout(&["-Wn"], &so);
    assert_eq!(notes.contains("IBT"), !matches!(cet, Cet::Legacy), "{notes}");
    assert_eq!(notes.contains("SHSTK"), matches!(cet, Cet::Full), "{notes}");
    so
}

fn main(t: &mut TestDir, source: &str, cet: Cet, deps: &[&Path], static_link: bool) -> PathBuf {
    let object = t.obj("main.c", source, &["-fPIE", "-mshstk", cet.cc()]);
    let inputs = std::iter::once(object.as_path()).chain(deps.iter().copied()).collect::<Vec<_>>();
    let flags = if static_link { &["-static", "-no-pie"][..] } else { &["-pie", "-Wl,-rpath,$ORIGIN", "-ldl"][..] };
    link(t, "cet", &inputs, cet, flags)
}

fn run(image: &Path, tunable: &str) -> Vec<u8> {
    output_ok(Command::new(image).env_remove("LD_LIBRARY_PATH").env("GLIBC_TUNABLES", tunable), "run glibc CET fixture")
        .stdout
}

fn legacy_calls(open_first: bool, via_loader: bool, cet: Cet) {
    let mut t = TestDir::new();
    let first = dso(&mut t, "first.so", "int first(void) {return 0x1234678;}", Cet::Legacy, None, false);
    let second = dso(&mut t, "second.so", "int second(void) {return 0xbadbeef;}", Cet::Legacy, None, false);
    let source = if open_first {
        r#"
#include <dlfcn.h>
#include <stdio.h>
int second(void);
int main(void) {
    void *handle = dlopen("first.so", RTLD_LAZY);
    if (!handle) {fputs(dlerror(), stderr);return 1;}
    int (*first)(void) = dlsym(handle, "first");
    if (!first) return 2;
    printf("%x %x\n", first(), second());
    return dlclose(handle);
}
"#
    } else {
        "#include <stdio.h>\nint first(void), second(void);\nint main(void) {printf(\"%x %x\\n\", first(), second());}"
    };
    let deps = if open_first { &[second.as_path()][..] } else { &[first.as_path(), second.as_path()][..] };
    let exe = main(&mut t, source, cet, deps, false);
    let observed = if via_loader {
        let headers = readelf_stdout(&["-Wl"], &exe);
        let loader = headers
            .lines()
            .find_map(|line| line.trim().strip_prefix("[Requesting program interpreter: ")?.strip_suffix(']'))
            .unwrap();
        output_ok(
            Command::new(loader).arg("--library-path").arg(t.dir.path()).arg(exe),
            "run CET executable with an explicit loader",
        )
        .stdout
    } else {
        run(&exe, "")
    };
    assert_eq!(observed, b"1234678 badbeef\n");
}

#[test]
fn tst_cet_legacy_1() {
    legacy_calls(false, false, Cet::Full);
}

#[test]
fn tst_cet_legacy_1a() {
    legacy_calls(false, true, Cet::Full);
}

#[test]
fn tst_cet_legacy_2() {
    legacy_calls(true, false, Cet::Branch);
}

#[test]
fn tst_cet_legacy_2a() {
    legacy_calls(true, false, Cet::Full);
}

#[test]
fn tst_cet_legacy_3() {
    let mut t = TestDir::new();
    let exe = main(&mut t, "#include <stdio.h>\nint main(void) {puts(\"PASS\");}", Cet::Legacy, &[], false);
    let notes = readelf_stdout(&["-Wn"], &exe);
    assert!(!notes.contains("IBT") && !notes.contains("SHSTK"), "{notes}");
    assert_eq!(run(&exe, ""), b"PASS\n");
}

fn open_legacy(tunable: &str, cet: Cet) {
    let mut t = TestDir::new();
    dso(&mut t, "legacy.so", "int test(void) {return 42;}", Cet::Legacy, None, false);
    let image = main(
        &mut t,
        r#"
#define _GNU_SOURCE
#include <dlfcn.h>
#include <stdio.h>
#include <string.h>
#include <sys/platform/x86.h>
int main(void) {
    void *h = dlopen("legacy.so", RTLD_LAZY);
    if (!h) {
        const char *error = dlerror();
        if (!error || !strstr(error, "SHSTK")) return 1;
        puts("refused");
        return 0;
    }
    if (CPU_FEATURE_ACTIVE(SHSTK) || CPU_FEATURE_ACTIVE(IBT)) return 2;
    int (*fn)(void) = dlsym(h, "test");
    if (!fn) return 3;
    printf("%d\n", fn());
    return dlclose(h);
}
"#,
        cet,
        &[],
        false,
    );
    let out = run(&image, tunable);
    assert!(out == b"42\n" || (tunable != "glibc.cpu.x86_shstk=off" && out == b"refused\n"), "{out:?}");
}

macro_rules! legacy_modes {
    ($($test:ident: $tunable:literal, $cet:ident;)*) => {
        $(
            #[test]
            fn $test() {
                open_legacy($tunable, Cet::$cet);
            }
        )*
    };
}

legacy_modes! {
    tst_cet_legacy_4:  "glibc.cpu.hwcaps=SHSTK", Branch;
    tst_cet_legacy_4a: "glibc.cpu.x86_shstk=permissive", Full;
    tst_cet_legacy_4b: "glibc.cpu.x86_shstk=on", Full;
    tst_cet_legacy_4c: "glibc.cpu.x86_shstk=off", Full;
}

fn legacy_with_dependency(pinned: bool, mask: bool) {
    let mut t = TestDir::new();
    let support = dso(
        &mut t,
        "support.so",
        "static int initialized;\n\
         static __attribute__((constructor)) void setup(void) {initialized=42;}\n\
         int value(void) {return initialized;}",
        Cet::Full,
        None,
        pinned,
    );
    let check = "int value(void); int check(void) {return value();}";
    dso(&mut t, "branch.so", check, Cet::Branch, Some(&support), false);
    dso(&mut t, "full.so", check, Cet::Full, Some(&support), false);
    let image = main(
        &mut t,
        r#"
#include <dlfcn.h>
#include <stdio.h>
#include <string.h>
#include <x86intrin.h>
static int open_one(const char *file, int possibly_refused) {
    int active = _get_ssp() != 0;
    void *h = dlopen(file, RTLD_LAZY);
    if (!h) {
        const char *error = dlerror();
        return active && possibly_refused && error && strstr(error, "SHSTK") ? 0 : 1;
    }
    int (*check)(void) = dlsym(h, "check");
    if (!check || check() != 42) return 2;
    return dlclose(h);
}
int main(void) {return open_one("branch.so", 1) || open_one("full.so", 0);}
"#,
        Cet::Full,
        &[],
        false,
    );
    let tunables = if mask { "glibc.cpu.hwcaps=-IBT,-SHSTK" } else { "" };
    assert!(run(&image, tunables).is_empty());
}

macro_rules! legacy_deps {
    ($($test:ident: $pinned:literal, $mask:literal;)*) => {
        $(
            #[test]
            fn $test() {
                legacy_with_dependency($pinned, $mask);
            }
        )*
    };
}

legacy_deps! {
    tst_cet_legacy_5a: false, false;
    tst_cet_legacy_5b: false, true;
    tst_cet_legacy_6a: true, false;
    tst_cet_legacy_6b: true, true;
}

fn shadow_stack_status(cet: Cet, static_link: bool) {
    if static_link && !glibc_static_available() {
        eprintln!("skipping static CET status: static glibc development files unavailable");
        return;
    }
    let mut t = TestDir::new();
    let image = main(
        &mut t,
        r#"
#include <stdio.h>
#include <x86intrin.h>
#include <sys/platform/x86.h>
int main(void) {printf("%d %d\n", _get_ssp() != 0, CPU_FEATURE_ACTIVE(SHSTK));}
"#,
        cet,
        &[],
        static_link,
    );
    let out = run(&image, "glibc.cpu.hwcaps=SHSTK");
    assert!(out == b"0 0\n" || out == b"1 1\n", "{out:?}");
}

macro_rules! status_cases {
    ($($test:ident: $cet:ident, $static:literal;)*) => {
        $(
            #[test]
            fn $test() {
                shadow_stack_status(Cet::$cet, $static);
            }
        )*
    };
}

status_cases! {
    tst_cet_legacy_10: Full, false;
    tst_cet_legacy_10_static: Full, true;
    tst_cet_legacy_10a: Legacy, false;
    tst_cet_legacy_10a_static: Legacy, true;
}

#[test]
fn check_cet() {
    let mut t = TestDir::new();
    let object = dso(&mut t, "cet.so", "int exported(void) {return 42;}", Cet::Full, None, false);
    let notes = readelf_stdout(&["-Wn"], &object);
    assert!(notes.contains("x86 feature: IBT, SHSTK"), "{notes}");
}

#[test]
fn tst_cet_property_1() {
    let mut t = TestDir::new();
    let image = main(
        &mut t,
        r#"
#include <sys/platform/x86.h>
#include <stdio.h>
int main(void) {
    if (CPU_FEATURE_ACTIVE(IBT)) {
        if (!CPU_FEATURE_PRESENT(IBT)) return 1;
        puts("IBT");
    }
    return 0;
}
"#,
        Cet::Full,
        &[],
        false,
    );
    let notes = readelf_stdout(&["-Wn"], &image);
    assert!(notes.contains("IBT"), "{notes}");
    let status = run(&image, "");
    assert!(status.is_empty() || status == b"IBT\n");
    assert!(run(&image, "glibc.cpu.hwcaps=-IBT").is_empty());
}
