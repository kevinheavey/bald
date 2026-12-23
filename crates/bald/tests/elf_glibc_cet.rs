//! glibc x86 CET compatibility, feature reporting, and ELF property checks.
#![cfg(all(target_os = "linux", target_arch = "x86_64", target_env = "gnu"))]

use bald_test_support_base::elf_core::TestDir;
use bald_test_support_base::elf_libc::glibc_static_available;
use bald_test_support_base::elf_tools::{objdump_mnemonics, readelf_stdout};
use bald_test_support_drivers::CheckedCommand;
use bald_test_support_drivers::glibc::link_image;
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
    let mut command = with_bald("cc", t);
    command.args(inputs).args(flags).args(cet.ld());
    link_image(t, name, &mut command, &format!("link CET fixture {name}"))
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
    Command::new(image)
        .env_remove("LD_LIBRARY_PATH")
        .env("GLIBC_TUNABLES", tunable)
        .checked_as("run glibc CET fixture")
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
        Command::new(loader)
            .arg("--library-path")
            .arg(t.dir.path())
            .arg(exe)
            .checked_as("run CET executable with an explicit loader")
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
        eprintln!("skipping: static CET status: static glibc development files unavailable");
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

#[test]
fn tst_cet_property_2() {
    let mut t = TestDir::new();
    let provider = dso(
        &mut t,
        "targets.so",
        r#"
int increment(int input) {return input + 1;}
int decrement(int input) {return input - 1;}
"#,
        Cet::Full,
        None,
        false,
    );
    let image = main(
        &mut t,
        r#"
#include <stdio.h>
#include <sys/platform/x86.h>

int increment(int);
int decrement(int);

static int (*volatile target)(int);
__attribute__((noinline)) static int call_target(int value) {
    int (*call)(int) = target;
    return call(value);
}

int main(void) {
    target = increment;
    int up = call_target(41);
    target = decrement;
    int down = call_target(43);
    if (up != 42 || down != 42) return 1;
    printf("calls passed; IBT %d\n", CPU_FEATURE_ACTIVE(IBT) != 0);
    return 0;
}
"#,
        Cet::Full,
        &[&provider],
        false,
    );
    let notes = readelf_stdout(&["-Wn"], &image);
    assert!(notes.contains("IBT"), "{notes}");
    for symbol in ["increment", "decrement"] {
        let instructions = objdump_mnemonics("objdump", &provider, symbol);
        assert_eq!(instructions.first().map(String::as_str), Some("endbr64"), "{symbol}");
    }
    let result = run(&image, "");
    assert!(result == b"calls passed; IBT 0\n" || result == b"calls passed; IBT 1\n", "{result:?}");
    assert_eq!(run(&image, "glibc.cpu.hwcaps=-IBT"), b"calls passed; IBT 0\n");
}

#[derive(Clone, Copy)]
enum Entry {
    Main,
    InitArray,
    DsoInit,
}

const LEGACY_TRANSFER: &str = r#"
#include <setjmp.h>
static jmp_buf context;

__attribute__((noinline)) static void resume(int result) {
    longjmp(context, result);
}

static int transfer(void) {
    int result = setjmp(context);
    if (!result) resume(42);
    return result;
}
"#;

const LEGACY_INIT: &str = r#"
static int initialized;
__attribute__((constructor)) static void init(void) {
    initialized = transfer();
}

int init_result(void) {
    return initialized;
}
"#;

fn legacy_transfer(entry: Entry, static_link: bool, masked: bool) {
    if static_link && !glibc_static_available() {
        eprintln!("skipping: static shadow-stack compatibility: static glibc development files unavailable");
        return;
    }
    let mut t = TestDir::new();
    let (source, dso) = match entry {
        Entry::Main => (
            format!("{LEGACY_TRANSFER}\nint main(void) {{return transfer() != 42 || CPU_FEATURE_ACTIVE(SHSTK);}}"),
            None,
        ),
        Entry::InitArray => (
            format!(
                "{LEGACY_TRANSFER}{LEGACY_INIT}\nint main(void) {{return init_result() != 42 || CPU_FEATURE_ACTIVE(SHSTK);}}"
            ),
            None,
        ),
        Entry::DsoInit => (
            "int init_result(void); int main(void) {return init_result() != 42 || CPU_FEATURE_ACTIVE(SHSTK);}"
                .to_owned(),
            Some(dso(&mut t, "legacy-init.so", &format!("{LEGACY_TRANSFER}{LEGACY_INIT}"), Cet::Legacy, None, false)),
        ),
    };
    let source = format!("#include <sys/platform/x86.h>\n{source}");
    let deps: Vec<_> = dso.as_deref().into_iter().collect();
    let cet = if masked { Cet::Full } else { Cet::Legacy };
    let image = main(&mut t, &source, cet, &deps, static_link);
    let tunable = if masked { "glibc.cpu.hwcaps=-SHSTK" } else { "glibc.cpu.hwcaps=SHSTK" };
    assert!(run(&image, tunable).is_empty());
}

macro_rules! legacy_transfer_cases {
    ($($test:ident: $entry:ident, $static:literal, $masked:literal;)*) => {
        $(
            #[test]
            fn $test() {
                legacy_transfer(Entry::$entry, $static, $masked);
            }
        )*
    };
}

legacy_transfer_cases! {
    tst_shstk_legacy_1a: Main, false, false;
    tst_shstk_legacy_1a_static: Main, true, false;
    tst_shstk_legacy_1c: Main, false, true;
    tst_shstk_legacy_1c_static: Main, true, true;
    tst_shstk_legacy_1d: InitArray, false, false;
    tst_shstk_legacy_1d_static: InitArray, true, false;
    tst_shstk_legacy_1f: DsoInit, false, false;
}

fn call_unmarked_dso(cet: Cet, tunable: &str, static_link: bool) {
    if static_link && !glibc_static_available() {
        eprintln!("skipping: static CET compatibility: static glibc development files unavailable");
        return;
    }
    let mut t = TestDir::new();
    let library =
        dso(&mut t, "unmarked.so", "int legacy_target(int value) {return value + 1;}", Cet::Legacy, None, false);
    let source = r#"
#include <dlfcn.h>
#include <stdio.h>
#include <sys/platform/x86.h>

static int (*volatile target)(int);

int main(int argc, char **argv) {
    if (argc != 2) return 1;
    if (CPU_FEATURE_ACTIVE(IBT) || CPU_FEATURE_ACTIVE(SHSTK)) return 2;
    void *handle = dlopen(argv[1], RTLD_NOW | RTLD_LOCAL);
    if (!handle) {fputs(dlerror(), stderr); return 3;}
    target = dlsym(handle, "legacy_target");
    if (!target || target(41) != 42) return 4;
    return dlclose(handle);
}
"#;
    let object = t.obj("unmarked-caller.c", source, &["-fPIE", cet.cc()]);
    let flags = if static_link { &["-static", "-no-pie", "-ldl"][..] } else { &["-pie", "-ldl"][..] };
    let image = link(&t, "cet", &[&object], cet, flags);
    let notes = readelf_stdout(&["-Wn"], &image);
    assert_eq!(notes.contains("IBT") && notes.contains("SHSTK"), matches!(cet, Cet::Full), "{notes}");
    Command::new(image)
        .arg(library)
        .env_remove("LD_LIBRARY_PATH")
        .env("GLIBC_TUNABLES", tunable)
        .checked_as("call an unmarked shared-library target with CET inactive");
}

#[test]
fn tst_cet_legacy_7() {
    call_unmarked_dso(Cet::Legacy, "", false);
}

#[test]
fn tst_cet_legacy_9() {
    call_unmarked_dso(Cet::Full, "glibc.cpu.hwcaps=-IBT,-SHSTK", false);
}

#[test]
fn tst_cet_legacy_9_static() {
    call_unmarked_dso(Cet::Full, "glibc.cpu.hwcaps=-IBT,-SHSTK", true);
}

#[test]
fn tst_cet_legacy_8() {
    let mut t = TestDir::new();
    let legacy =
        dso(&mut t, "legacy-ibt.so", "int legacy_target(int value) {return value + 1;}", Cet::Legacy, None, false);
    let marked =
        dso(&mut t, "marked-ibt.so", "int marked_target(int value) {return value + 1;}", Cet::Branch, None, false);
    let object = t.obj(
        "ibt-check.c",
        r#"
#include <dlfcn.h>
#include <pthread.h>
#include <stdio.h>
#include <string.h>
#include <sys/platform/x86.h>

static pthread_barrier_t finished;

static void *hold_thread(void *unused) {
    pthread_barrier_wait(&finished);
    return NULL;
}

static int check_loader(void) {
    int ibt = CPU_FEATURE_ACTIVE(IBT) != 0;
    void *legacy = dlopen("legacy-ibt.so", RTLD_NOW | RTLD_LOCAL);
    if (ibt) {
        if (legacy) {
            dlclose(legacy);
            return 1;
        }
        const char *error = dlerror();
        if (!error || !strstr(error, "IBT")) return 2;
    } else {
        if (!legacy) return 3;
        int (*target)(int) = dlsym(legacy, "legacy_target");
        if (!target || target(41) != 42 || dlclose(legacy)) return 4;
    }

    void *marked = dlopen("marked-ibt.so", RTLD_NOW | RTLD_LOCAL);
    if (!marked) return 5;
    int (*target)(int) = dlsym(marked, "marked_target");
    if (!target || target(41) != 42 || dlclose(marked)) return 6;
    if (ibt != (CPU_FEATURE_ACTIVE(IBT) != 0)) return 7;
    printf("IBT %d\n", ibt);
    return 0;
}

int main(void) {
    pthread_t thread;
    if (pthread_barrier_init(&finished, NULL, 2) || pthread_create(&thread, NULL, hold_thread, NULL))
        return 8;
    int result = check_loader();
    pthread_barrier_wait(&finished);
    if (pthread_join(thread, NULL) || pthread_barrier_destroy(&finished))
        return 9;
    return result;
}
"#,
        &["-fPIE", Cet::Branch.cc()],
    );
    let image = link(&t, "cet", &[&object], Cet::Branch, &["-pie", "-Wl,-rpath,$ORIGIN", "-pthread", "-ldl"]);

    let legacy_code = objdump_mnemonics("objdump", &legacy, "legacy_target");
    assert!(!legacy_code.is_empty() && legacy_code[0] != "endbr64");
    let marked_code = objdump_mnemonics("objdump", &marked, "marked_target");
    assert_eq!(marked_code.first().map(String::as_str), Some("endbr64"));

    let result = run(&image, "glibc.cpu.x86_shstk=off");
    assert!(result == b"IBT 0\n" || result == b"IBT 1\n", "{result:?}");
    assert_eq!(run(&image, "glibc.cpu.x86_shstk=off:glibc.cpu.x86_ibt=off"), b"IBT 0\n");
    if result == b"IBT 0\n" {
        eprintln!("IBT inactive: verified the legacy load path");
    }
}

const SHADOW_PROBE: &str = include_str!("fixtures/glibc/cet_signal_stack.c");

const SHADOW_INIT: &str = r#"
static int initial_state = -1;

__attribute__((constructor)) static void snapshot_shadow_stack(void) {
    initial_state = verify_shadow_signal();
}

int initial_shadow_state(void) {
    return initial_state;
}
"#;

const SHADOW_START: &str = r#"
#include <stdio.h>

int verify_shadow_signal(void);
int initial_shadow_state(void);

int main(void) {
    int initial = initial_shadow_state();
    if (initial < 0 || verify_shadow_signal() != initial)
        return 1;
    printf("SHSTK %d\n", initial);
    return 0;
}
"#;

fn shadow_stack_signal(entry: Entry, static_link: bool) {
    if static_link && !glibc_static_available() {
        eprintln!("skipping: static shadow-stack signal checks: static glibc development files unavailable");
        return;
    }
    let mut t = TestDir::new();
    let (source, provider) = match entry {
        Entry::Main => (
            format!(
                "{SHADOW_PROBE}\nint initial_shadow_state(void) {{return verify_shadow_signal();}}\n{SHADOW_START}"
            ),
            None,
        ),
        Entry::InitArray => (format!("{SHADOW_PROBE}{SHADOW_INIT}{SHADOW_START}"), None),
        Entry::DsoInit => (
            SHADOW_START.to_owned(),
            Some(dso(&mut t, "marked-init.so", &format!("{SHADOW_PROBE}{SHADOW_INIT}"), Cet::Full, None, false)),
        ),
    };
    let deps: Vec<_> = provider.as_deref().into_iter().collect();
    let image = main(&mut t, &source, Cet::Full, &deps, static_link);
    assert!(readelf_stdout(&["-Wn"], &image).contains("SHSTK"));
    let result = run(&image, "glibc.cpu.x86_shstk=on");
    assert!(result == b"SHSTK 0\n" || result == b"SHSTK 1\n", "{result:?}");
    assert_eq!(run(&image, "glibc.cpu.x86_shstk=off"), b"SHSTK 0\n");
    if result == b"SHSTK 0\n" {
        eprintln!("SHSTK inactive: verified alternate-stack signal delivery without hardware shadow stack");
    }
}

macro_rules! shadow_stack_signal_cases {
    ($($test:ident: $entry:ident, $static:literal;)*) => {
        $(
            #[test]
            fn $test() {
                shadow_stack_signal(Entry::$entry, $static);
            }
        )*
    };
}

shadow_stack_signal_cases! {
    tst_shstk_legacy_1b: Main, false;
    tst_shstk_legacy_1b_static: Main, true;
    tst_shstk_legacy_1e: InitArray, false;
    tst_shstk_legacy_1e_static: InitArray, true;
    tst_shstk_legacy_1g: DsoInit, false;
}
