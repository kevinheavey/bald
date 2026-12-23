//! IFUNC relocation, lookup and visibility cases from glibc's elf suite.
#![cfg(all(target_os = "linux", target_arch = "x86_64", target_env = "gnu"))]

use bald_test_support_base::elf_core::TestDir;
use bald_test_support_base::elf_libc::glibc_static_available;
use bald_test_support_base::elf_tools::readelf_stdout;
use bald_test_support_drivers::CheckedCommand;
use bald_test_support_drivers::glibc::link_image;
use bald_test_support_dynamic::driver::with_bald;
use std::path::{Path, PathBuf};
use std::process::Command;

const VISIBILITY: &str = r#"
typedef int Function(void);
__attribute__((visibility("protected"))) int selector = -1;
static int negative(void) { return -1; }
static int zero(void) { return 0; }
static int positive(void) { return 1; }
static Function *public_resolver(void) { return selector < 0 ? negative : positive; }
static Function *hidden_resolver(void) { return selector < 0 ? positive : zero; }
static Function *protected_resolver(void) { return selector < 0 ? zero : negative; }
int foo(void) __attribute__((ifunc("public_resolver")));
int foo_hidden(void) __attribute__((ifunc("hidden_resolver"), visibility("hidden")));
int foo_protected(void) __attribute__((ifunc("protected_resolver"), visibility("protected")));
#ifndef POINTER_ONLY
extern int ret_foo, ret_foo_hidden, ret_foo_protected;
Function *get_foo_p(void) { ret_foo = foo(); return foo; }
Function *get_foo_hidden_p(void) { ret_foo_hidden = foo_hidden(); return foo_hidden; }
Function *get_foo_protected_p(void) { ret_foo_protected = foo_protected(); return foo_protected; }
#endif
"#;

const VISIBILITY_MAIN: &str = r#"
#include <stdio.h>
typedef int Function(void);
int ret_foo, ret_foo_hidden, ret_foo_protected;
int foo(void), foo_protected(void);
Function *get_foo_p(void), *get_foo_hidden_p(void), *get_foo_protected_p(void);
Function *volatile saved_foo = foo;
#if defined(__PIE__) || defined(OVERRIDE)
Function *volatile saved_protected = foo_protected;
#endif
#ifdef OVERRIDE
int foo(void) { return -30; }
int foo_hidden(void) { return -20; }
int foo_protected(void) { return -40; }
#endif
int main(void) {
    printf("%d %d %d %d\n", saved_foo == foo, foo(), saved_foo(), foo_protected());
    Function *public = get_foo_p();
    Function *hidden = get_foo_hidden_p();
    Function *protected = get_foo_protected_p();
    printf("%d %d %d %d %d %d %d\n", public == foo,
           public(), ret_foo, hidden(), ret_foo_hidden, protected(), ret_foo_protected);
#if defined(__PIE__) || defined(OVERRIDE)
    printf("%d %d %d\n", saved_protected == foo_protected, saved_protected(), protected == foo_protected);
#endif
#ifdef OVERRIDE
    printf("%d\n", foo_hidden());
#endif
    return 0;
}
"#;

const POINTER_MAIN: &str = r#"
#include <stdio.h>
typedef int Function(void);
int foo(void), foo_protected(void);
static __attribute__((noinline)) Function *get_symbol(void) { return foo; }
#ifdef __PIE__
static __attribute__((noinline)) Function *get_protected(void) { return foo_protected; }
#endif
int main(void) {
    printf("%d\n", get_symbol()());
#ifdef __PIE__
    printf("%d\n", get_protected()());
#endif
    return 0;
}
"#;

const LOCAL_IFUNC: &str = r#"
typedef int Function(void);
static int body(void) { return -30; }
static Function *resolve(void) { return body; }
int foo(void) __attribute__((ifunc("resolve")));
Function *volatile saved_foo = foo;
static __attribute__((noinline)) Function *got_symbol(void) { return foo; }
static __attribute__((noinline)) Function *saved_symbol(void) { return saved_foo; }
"#;

const LOCAL_MAIN: &str = r#"
#include <stdio.h>
#ifdef PIE_DSO
int dso_call(void);
Function *dso_pointer(void);
#endif
int main(void) {
    Function *got = got_symbol(), *saved = saved_symbol();
    printf("%d %d %d %d %d %d %d\n",
           got == foo, saved == saved_foo, saved == got,
           got(), saved(), saved_foo(), foo());
#ifdef PIE_DSO
    printf("%d %d %d\n", dso_pointer() == saved_foo, dso_pointer()(), dso_call());
#endif
    return 0;
}
"#;

const LOCAL_DSO: &str = r#"
typedef int Function(void);
extern Function foo;
extern Function *volatile saved_foo;
Function *dso_pointer(void) { return saved_foo; }
int dso_call(void) { return foo(); }
"#;

const RESOLVER_COUNTS: &str = r#"
#include <stdio.h>
typedef int Function(void);
static volatile int implementations, resolutions;
static int implementation(void) { ++implementations; return 0x3a88d66d; }
static Function *resolver(void) { ++resolutions; return implementation; }
static int magic(void) __attribute__((ifunc("resolver")));
int main(void) {
    int before = implementations;
    int value = magic();
    printf("%d %d %d %d\n", before, value, resolutions, implementations);
    return 0;
}
"#;

const DLOPEN_MAIN: &str = r#"
#include <dlfcn.h>
#include <stdio.h>
typedef int Function(void);
int foo(void) { return -30; }
int foo_hidden(void) { return -20; }
int foo_protected(void) { return -40; }
int main(void) {
    void *handle = dlopen("ifunc.so", RTLD_LAZY);
    if (!handle) { fprintf(stderr, "%s\n", dlerror()); return 1; }
    Function *direct = dlsym(handle, "foo");
    Function *(*get_public)(void) = dlsym(handle, "get_foo_p");
    Function *(*get_hidden)(void) = dlsym(handle, "get_foo_hidden_p");
    Function *(*get_protected)(void) = dlsym(handle, "get_foo_protected_p");
    int *rp = dlsym(handle, "ret_foo"), *rh = dlsym(handle, "ret_foo_hidden");
    int *rt = dlsym(handle, "ret_foo_protected");
    if (!direct || !get_public || !get_hidden || !get_protected || !rp || !rh || !rt) return 2;
    Function *p = get_public(), *h = get_hidden(), *t = get_protected();
    printf("%d %d %d %d %d %d %d %d %d %d %d %d\n",
           direct(), p == foo, foo(), *rp, p(), foo_hidden(), *rh, h(),
           t != foo_protected, foo_protected(), *rt, t());
    return dlclose(handle);
}
"#;

#[derive(Clone, Copy, PartialEq, Eq)]
enum Layout {
    Dynamic,
    Dso,
    Static,
}

fn link(t: &TestDir, name: &str, objects: &[&Path], flags: &[&str]) -> PathBuf {
    let mut command = with_bald("cc", t);
    command.args(objects).args(flags).arg("-Wl,-rpath,$ORIGIN");
    link_image(t, name, &mut command, &format!("link {name}"))
}

fn run(exe: &Path) -> String {
    let output =
        Command::new(exe).env_remove("LD_BIND_NOW").env_remove("LD_LIBRARY_PATH").checked_as("run IFUNC fixture");
    String::from_utf8(output.stdout).unwrap()
}

fn ifunc_fixture(family: u8, main_pic: &str, dep_pic: &str, layout: Layout, override_foo: bool) {
    if layout == Layout::Static && !glibc_static_available() {
        eprintln!("skipping: static IFUNC link: static glibc development files unavailable");
        return;
    }

    let mut t = TestDir::new();
    let mut main_source = String::new();
    let mut deps = Vec::new();
    match family {
        1 | 4 | 5 => {
            let main = if family == 5 { POINTER_MAIN } else { VISIBILITY_MAIN };
            let deps_source =
                if family == 5 { format!("#define POINTER_ONLY\n{VISIBILITY}") } else { VISIBILITY.to_owned() };
            if family == 4 {
                main_source.push_str(&deps_source);
            } else {
                let dep = t.obj("dep.c", &deps_source, &[dep_pic]);
                deps.push(if layout == Layout::Dso {
                    link(&t, "ifunc.so", &[&dep], &["-shared", "-Wl,-soname,ifunc.so"])
                } else {
                    dep
                });
            }
            if override_foo {
                main_source.push_str("#define OVERRIDE\n");
            }
            main_source.push_str(main);
        }
        2 => {
            let source = format!(
                "{VISIBILITY}\nint second(void) __attribute__((ifunc(\"hidden_resolver\")));\n\
                 int third(void) __attribute__((ifunc(\"protected_resolver\")));"
            );
            deps.push(t.obj("dep.c", &source, &[dep_pic, "-DPOINTER_ONLY"]));
            main_source.push_str("#include <stdio.h>\nint foo(void); int main(void) { printf(\"%d\\n\", foo()); }");
        }
        6 | 7 => {
            if family == 6 {
                main_source.push_str("#define PIE_DSO\n");
                let dep = t.obj("dep.c", LOCAL_DSO, &["-fPIC"]);
                deps.push(link(&t, "ifunc.so", &[&dep], &["-shared", "-Wl,-soname,ifunc.so,-z,lazy"]));
            }
            main_source.push_str(LOCAL_IFUNC);
            main_source.push_str(LOCAL_MAIN);
        }
        9 => main_source.push_str(RESOLVER_COUNTS),
        _ => unreachable!(),
    }
    let main = t.obj("main.c", &main_source, &[main_pic, "-fno-stack-protector"]);
    let objects = std::iter::once(main.as_path()).chain(deps.iter().map(PathBuf::as_path)).collect::<Vec<_>>();
    let mode = if main_pic == "-fPIE" { "-pie" } else { "-no-pie" };
    let mut flags = vec![mode, "-Wl,-z,lazy"];
    if layout == Layout::Static {
        flags.push("-static");
    }
    let image = link(&t, "ifunc", &objects, &flags);
    let trace = run(&image);
    match family {
        1 | 4 if override_foo => assert_eq!(trace, "1 -30 -30 -40\n1 -30 -30 1 1 0 0\n1 -40 0\n-20\n"),
        1 | 4 => {
            let expected = "1 -1 -1 0\n1 -1 -1 1 1 0 0\n";
            if main_pic == "-fPIE" {
                // The DSO-local IFUNC address can be the implementation while
                // the executable sees its PLT entry. Both pointers must work.
                let protected = trace.strip_prefix(expected).unwrap_or_else(|| panic!("{trace}"));
                assert!(matches!(protected, "1 0 0\n" | "1 0 1\n"), "{trace}");
            } else {
                assert_eq!(trace, expected);
            }
        }
        2 => assert_eq!(trace, "-1\n"),
        5 => assert_eq!(trace, if main_pic == "-fPIE" { "-1\n0\n" } else { "-1\n" }),
        6 | 7 => {
            let mut lines = trace.lines();
            let local = lines.next().unwrap();
            assert!(
                local == "1 1 1 -30 -30 -30 -30" || (main_pic == "-fPIE" && local == "1 1 0 -30 -30 -30 -30"),
                "{trace}"
            );
            if family == 6 {
                assert_eq!(lines.next(), Some("1 -30 -30"), "{trace}");
            }
            assert_eq!(lines.next(), None, "{trace}");
        }
        9 => {
            let nums = trace.split_whitespace().map(|value| value.parse::<i32>().unwrap()).collect::<Vec<_>>();
            let [before, value, resolutions, implementations] = nums[..] else { panic!("{trace}") };
            assert_eq!((before, value, implementations), (0, 0x3a88d66d, 1));
            assert!(resolutions > 0);
            let relocations = readelf_stdout(&["-Wr"], &image);
            assert!(relocations.contains("R_X86_64_IRELATIVE"), "{relocations}");
        }
        _ => unreachable!(),
    }
}

macro_rules! cases {
    ($($name:ident: $family:literal, $main:literal, $dep:literal, $layout:ident, $override:literal;)*) => {
        $(
            #[test]
            fn $name() {
                ifunc_fixture($family, $main, $dep, Layout::$layout, $override);
            }
        )*
    };
}

cases! {
    ifuncmain1:           1, "-fno-pic", "-fPIC",    Dso,     false;
    ifuncmain1pic:        1, "-fPIC",    "-fPIC",    Dso,     false;
    ifuncmain1pie:        1, "-fPIE",    "-fPIC",    Dso,     false;
    ifuncmain1picstatic:  1, "-fPIC",    "-fPIC",    Static,  false;
    ifuncmain1static:     1, "-fno-pic", "-fno-pic", Static,  false;
    ifuncmain1staticpic:  1, "-fPIC",    "-fPIC",    Dynamic, false;
    ifuncmain1staticpie:  1, "-fPIE",    "-fPIC",    Dynamic, false;
    ifuncmain1vis:        1, "-fno-pic", "-fPIC",    Dso,     true;
    ifuncmain1vispic:     1, "-fPIC",    "-fPIC",    Dso,     true;
    ifuncmain1vispie:     1, "-fPIE",    "-fPIC",    Dso,     true;
    ifuncmain2:           2, "-fno-pic", "-fno-pic", Dynamic, false;
    ifuncmain2pic:        2, "-fPIC",    "-fPIC",    Dynamic, false;
    ifuncmain2picstatic:  2, "-fPIC",    "-fPIC",    Static,  false;
    ifuncmain2static:     2, "-fno-pic", "-fno-pic", Static,  false;
    ifuncmain4:           4, "-fno-pic", "-fno-pic", Dynamic, false;
    ifuncmain4picstatic:  4, "-fPIC",    "-fPIC",    Static,  false;
    ifuncmain4static:     4, "-fno-pic", "-fno-pic", Static,  false;
    ifuncmain5:           5, "-fno-pic", "-fPIC",    Dso,     false;
    ifuncmain5pic:        5, "-fPIC",    "-fPIC",    Dso,     false;
    ifuncmain5picstatic:  5, "-fPIC",    "-fPIC",    Static,  false;
    ifuncmain5pie:        5, "-fPIE",    "-fPIC",    Dso,     false;
    ifuncmain5static:     5, "-fno-pic", "-fno-pic", Static,  false;
    ifuncmain5staticpic:  5, "-fPIC",    "-fPIC",    Dynamic, false;
    ifuncmain6pie:        6, "-fPIE",    "-fPIC",    Dso,     false;
    ifuncmain7:           7, "-fno-pic", "-fno-pic", Dynamic, false;
    ifuncmain7pic:        7, "-fPIC",    "-fPIC",    Dynamic, false;
    ifuncmain7picstatic:  7, "-fPIC",    "-fPIC",    Static,  false;
    ifuncmain7pie:        7, "-fPIE",    "-fPIC",    Dynamic, false;
    ifuncmain7static:     7, "-fno-pic", "-fno-pic", Static,  false;
    ifuncmain9:           9, "-fno-pic", "-fno-pic", Dynamic, false;
    ifuncmain9pic:        9, "-fPIC",    "-fPIC",    Dynamic, false;
    ifuncmain9picstatic:  9, "-fPIC",    "-fPIC",    Static,  false;
    ifuncmain9pie:        9, "-fPIE",    "-fPIC",    Dynamic, false;
    ifuncmain9static:     9, "-fno-pic", "-fno-pic", Static,  false;
}

#[test]
fn ifuncmain3() {
    let mut t = TestDir::new();
    let mut source = VISIBILITY.to_owned();
    source.push_str("int ret_foo, ret_foo_hidden, ret_foo_protected;");
    let deps = t.obj("dep.c", &source, &["-fPIC"]);
    link(&t, "ifunc.so", &[&deps], &["-shared", "-Wl,-soname,ifunc.so"]);
    let main = t.obj("main.c", DLOPEN_MAIN, &["-fno-pic"]);
    let image = link(&t, "ifunc-dlopen", &[&main], &["-no-pie", "-rdynamic", "-ldl"]);
    assert_eq!(run(&image), "-1 1 -30 -30 -30 -20 1 1 1 -40 0 0\n");
}

fn trace_without_resolving(now: bool) {
    let mut t = TestDir::new();
    let main = t.obj(
        "main.c",
        r#"
#include <unistd.h>
static int target(void) {return 0;}
static int (*resolve(void))(void) {
    /* A distinct, deterministic status detects unintended execution. */
    _exit(73);
    return target;
}
static int probe(void) __attribute__((ifunc("resolve")));
int (*volatile address)(void) = probe;
int main(void) {return 1;}
"#,
        &["-fPIE"],
    );
    let flag = if now { "-Wl,-z,now" } else { "-Wl,-z,lazy" };
    let exe = link(&t, "trace", &[&main], &["-pie", flag]);
    let relocs = readelf_stdout(&["-Wr"], &exe);
    assert!(relocs.contains("R_X86_64_IRELATIVE"), "{relocs}");
    let headers = readelf_stdout(&["-Wl"], &exe);
    let ld = headers
        .lines()
        .find_map(|line| line.trim().strip_prefix("[Requesting program interpreter: ")?.strip_suffix(']'))
        .unwrap();
    Command::new(ld).env_clear().arg("--verify").arg(&exe).checked_as("verify executable with an IFUNC");
    let trace = Command::new(ld)
        .env_clear()
        .env("LD_TRACE_LOADED_OBJECTS", "1")
        .arg(&exe)
        .checked_as("trace dependencies without running IFUNC resolution");
    let listing = String::from_utf8(trace.stdout).unwrap();
    assert!(listing.contains("libc.so.6"), "{listing}");
}

#[test]
fn tst_ifunc_fault_lazy() {
    trace_without_resolving(false);
}

#[test]
fn tst_ifunc_fault_bindnow() {
    trace_without_resolving(true);
}

#[test]
fn tst_ifunc_textrel() {
    let mut t = TestDir::new();
    let pointer = t.obj(
        "address.S",
        r#"
.text
.globl address
.hidden address
.type address,@object
.p2align 3
address:
    .quad address
.size address,.-address
.section .note.GNU-stack,"",@progbits
"#,
        &["-fPIE"],
    );
    let main = t.obj(
        "main.c",
        r#"
#include <stdint.h>
extern const volatile uintptr_t address __attribute__((visibility("hidden")));
static int correct(void) {return address == (uintptr_t)&address;}
static int (*resolve(void))(void) {return correct;}
static int call(void) __attribute__((ifunc("resolve")));
int main(void) {return !call();}
"#,
        &["-fPIE"],
    );
    let exe = link(&t, "textrel", &[&main, &pointer], &["-pie", "-Wl,-z,notext"]);
    let dynamic = readelf_stdout(&["-Wd"], &exe);
    let relocs = readelf_stdout(&["-Wr"], &exe);
    assert!(dynamic.contains("(TEXTREL)") && relocs.contains("R_X86_64_IRELATIVE"), "{dynamic}\n{relocs}");
    assert!(run(&exe).is_empty());
}
