//! Process-local startup and threading state checks from glibc's elf suite.
#![cfg(all(target_os = "linux", target_arch = "x86_64", target_env = "gnu"))]

use bald_test_support_base::elf_core::{TestDir, output_ok};
use bald_test_support_base::elf_libc::glibc_static_available;
use bald_test_support_drivers::CheckedCommand;
use bald_test_support_dynamic::driver::with_bald;
use bald_test_support_host_tools::skip_unless;
use std::path::{Path, PathBuf};
use std::process::Command;

fn link(t: &TestDir, name: &str, inputs: &[&Path], flags: &[&str]) -> PathBuf {
    let output = t.path(name);
    output_ok(
        with_bald("cc", t).args(inputs).args(flags).arg("-o").arg(&output),
        &format!("link glibc process state fixture {name}"),
    );
    output
}

fn module(t: &mut TestDir, name: &str, source: &str) -> PathBuf {
    let object = t.obj(&format!("{name}.c"), source, &["-fPIC"]);
    link(t, name, &[&object], &["-shared", &format!("-Wl,-soname,{name}")])
}

fn run(t: &TestDir, exe: &Path) -> String {
    let output = Command::new(exe).env("LD_LIBRARY_PATH", t.dir.path()).checked_as("run glibc process state fixture");
    String::from_utf8(output.stdout).unwrap()
}

const SINGLE_MODULE: &str = "#include <sys/single_threaded.h>\nint read_state(void) {return !!__libc_single_threaded;}";

#[test]
fn tst_single_threaded() {
    let mut t = TestDir::new();
    let startup = module(&mut t, "startup.so", SINGLE_MODULE);
    for name in ["ordinary.so", "separate.so"] {
        module(&mut t, name, SINGLE_MODULE);
    }
    let main = t.obj(
        "main.c",
        r#"
#define _GNU_SOURCE
#include <dlfcn.h>
#include <stdlib.h>
#include <sys/single_threaded.h>
#include <sys/wait.h>
#include <unistd.h>
#include <stdio.h>
int read_state(void);
static int (*ordinary)(void), (*separate)(void);
static void check_fork(void) {
    pid_t child = fork();
    if (child < 0) abort();
    if (child == 0) _exit(!__libc_single_threaded || !read_state()
                          || (ordinary && !ordinary()) || (separate && separate()));
    int status;
    if (waitpid(child, &status, 0) != child || !WIFEXITED(status) || WEXITSTATUS(status)) abort();
}
int main(void) {
    printf("%d %d\n", !!__libc_single_threaded, read_state());
    check_fork();
    void *ordinary_handle = dlopen("ordinary.so", RTLD_LAZY);
    if (!ordinary_handle || !(ordinary = dlsym(ordinary_handle, "read_state"))) return 1;
    printf("%d\n", ordinary());
    check_fork();
    void *separate_handle = dlmopen(LM_ID_NEWLM, "separate.so", RTLD_LAZY);
    if (!separate_handle || !(separate = dlsym(separate_handle, "read_state"))) return 2;
    printf("%d\n", separate());
    check_fork();
    return dlclose(separate_handle) || dlclose(ordinary_handle);
}
"#,
        &["-fPIE"],
    );
    let exe = link(&t, "single", &[&main, &startup], &["-pie", "-ldl", "-Wl,-rpath,$ORIGIN"]);
    assert_eq!(run(&t, &exe), "1 1\n1\n0\n");
}

fn static_state_check(dlopen: bool) {
    skip_unless!(
        glibc_static_available(),
        "skipping static glibc process state check: static development files unavailable"
    );
    let mut t = TestDir::new();
    let source = if dlopen {
        module(&mut t, "ordinary.so", SINGLE_MODULE);
        r#"
#include <dlfcn.h>
#include <sys/single_threaded.h>
#include <stdio.h>
int read_state(void);
int main(void) {
    printf("%d %d\n", !!__libc_single_threaded, read_state());
    if (dlopen("missing-single-threaded.so", RTLD_LAZY)) return 1;
    printf("%d %d\n", !!__libc_single_threaded, read_state());
    void *handle = dlopen("ordinary.so", RTLD_LAZY);
    if (!handle) return 2;
    int (*inner)(void) = dlsym(handle, "read_state");
    if (!inner) return 3;
    printf("%d %d %d\n", !!__libc_single_threaded, read_state(), inner());
    return dlclose(handle);
}
"#
    } else {
        "#include <stdio.h>\n#include <sys/single_threaded.h>\nint main(void) {printf(\"%d\\n\", !!__libc_single_threaded);}"
    };
    let object = t.obj("main.c", source, &["-fno-pie"]);
    let mut inputs = vec![object];
    if dlopen {
        inputs.push(t.obj("static-state.c", SINGLE_MODULE, &["-fno-pie"]));
    }
    let refs = inputs.iter().map(PathBuf::as_path).collect::<Vec<_>>();
    let exe = link(&t, "static-single", &refs, &["-static", "-no-pie", "-ldl"]);
    assert_eq!(run(&t, &exe), if dlopen { "1 1\n1 1\n1 1 0\n" } else { "1\n" });
}

#[test]
fn tst_single_threaded_static() {
    static_state_check(false);
}

#[test]
fn tst_single_threaded_static_dlopen() {
    static_state_check(true);
}

fn pthread_state(static_link: bool) {
    if static_link && !glibc_static_available() {
        eprintln!("skipping static pthread state check: static glibc development files unavailable");
        return;
    }
    let mut t = TestDir::new();
    let startup = (!static_link).then(|| module(&mut t, "startup.so", SINGLE_MODULE));
    if !static_link {
        for name in ["early.so", "late.so", "separate.so"] {
            module(&mut t, name, SINGLE_MODULE);
        }
    }
    let source = r#"
#define _GNU_SOURCE
#include <dlfcn.h>
#include <pthread.h>
#include <stdio.h>
#include <sys/single_threaded.h>
#include <sys/wait.h>
#include <stdlib.h>
#include <unistd.h>
#ifndef STATIC
int read_state(void);
static int (*early)(void), (*late)(void), (*separate)(void);
#endif
static pthread_barrier_t first, second;
static void expect(int state) {
    if (!!__libc_single_threaded != state) abort();
#ifndef STATIC
    if (read_state() != state || (early && early() != state)) abort();
    if ((late && late()) || (separate && separate())) abort();
#endif
}
static void *worker(void *which) {
    expect(0);
    pthread_barrier_wait(&first);
    expect(0);
    if (which) pthread_barrier_wait(&second);
    expect(0);
    return 0;
}
#ifndef STATIC
static void fork_check(int state) {
    pid_t child = fork();
    if (child < 0) abort();
    if (child == 0) { expect(state); _exit(0); }
    int status;
    if (waitpid(child, &status, 0) != child || !WIFEXITED(status) || WEXITSTATUS(status)) abort();
}
#endif
int main(void) {
    expect(1);
#ifndef STATIC
    fork_check(1);
    void *early_handle = dlopen("early.so", RTLD_LAZY);
    if (!early_handle || !(early = dlsym(early_handle, "read_state"))) return 1;
    expect(1);
#endif
    pthread_t t1, t2;
    if (pthread_barrier_init(&first, 0, 3) || pthread_barrier_init(&second, 0, 2)) return 2;
    if (pthread_create(&t1, 0, worker, 0)) return 3;
    expect(0);
#ifndef STATIC
    fork_check(0);
#endif
    if (pthread_create(&t2, 0, worker, &t2)) return 4;
    expect(0);
#ifndef STATIC
    void *late_handle = dlopen("late.so", RTLD_LAZY);
    if (!late_handle || !(late = dlsym(late_handle, "read_state"))) return 5;
    void *separate_handle = dlmopen(LM_ID_NEWLM, "separate.so", RTLD_LAZY);
    if (!separate_handle || !(separate = dlsym(separate_handle, "read_state"))) return 6;
    expect(0);
    fork_check(0);
#endif
    pthread_barrier_wait(&first);
    if (pthread_join(t1, 0)) return 7;
    expect(0);
    pthread_barrier_wait(&second);
    if (pthread_join(t2, 0)) return 8;
    printf("%d\n", !!__libc_single_threaded);
#ifndef STATIC
    if (dlclose(separate_handle) || dlclose(late_handle) || dlclose(early_handle)) return 9;
#endif
    return 0;
}
"#;
    let cc = if static_link { &["-DSTATIC", "-fno-pie"][..] } else { &["-fPIE"][..] };
    let object = t.obj("thread.c", source, cc);
    let inputs = std::iter::once(object.as_path()).chain(startup.as_deref()).collect::<Vec<_>>();
    let flags = if static_link {
        &["-static", "-no-pie", "-pthread"][..]
    } else {
        &["-pie", "-ldl", "-pthread", "-Wl,-rpath,$ORIGIN"][..]
    };
    let exe = link(&t, "thread-check", &inputs, flags);
    let state = run(&t, &exe);
    assert!(matches!(state.as_str(), "0\n" | "1\n"), "{state}");
}

#[test]
fn tst_single_threaded_pthread() {
    pthread_state(false);
}

#[test]
fn tst_single_threaded_pthread_static() {
    pthread_state(true);
}

#[test]
fn tst_startup_errno() {
    let mut t = TestDir::new();
    let source = r#"
#include <errno.h>
#include <stdio.h>
static int before = -1;
static __attribute__((constructor)) void startup(void) {before = errno;}
int main(void) {
    int at_main = errno;
    printf("%d %d\n", before, at_main);
    return 0;
}
"#;
    let main = t.obj("errno.c", source, &["-fPIE"]);
    let exe = link(&t, "errno-check", &[&main], &["-pie"]);
    assert_eq!(run(&t, &exe), "0 0\n");
}

#[test]
fn tst_getauxval_static() {
    skip_unless!(glibc_static_available(), "skipping static getauxval: static glibc development files unavailable");
    let mut t = TestDir::new();
    module(
        &mut t,
        "auxval.so",
        r#"
#include <errno.h>
#include <sys/auxv.h>
unsigned long wrapped(unsigned long type, int *error) {
    errno = 0;
    unsigned long result = getauxval(type);
    *error = errno;
    return result;
}
"#,
    );
    let main = t.obj(
        "auxval.c",
        r#"
#include <dlfcn.h>
#include <errno.h>
#include <stdio.h>
#include <sys/auxv.h>
int main(void) {
    void *h = dlopen("auxval.so", RTLD_LAZY);
    if (!h) return 1;
    unsigned long (*inner)(unsigned long, int *) = dlsym(h, "wrapped");
    if (!inner) return 2;
    unsigned long random = getauxval(AT_RANDOM);
    int error = -1;
    printf("%d\n", random != 0 && inner(AT_RANDOM, &error) == random);
    unsigned long missing;
    for (missing = AT_RANDOM + 1; missing < 1024; ++missing) {
        errno = 0;
        if (getauxval(missing) == 0 && errno == ENOENT) break;
    }
    unsigned long absent = inner(missing, &error);
    printf("%d %d\n", absent == 0, error);
    printf("%d %d\n", inner(AT_HWCAP, &error) == getauxval(AT_HWCAP),
           inner(AT_HWCAP2, &error) == getauxval(AT_HWCAP2));
    return dlclose(h);
}
"#,
        &["-fno-pie"],
    );
    let exe = link(&t, "outer", &[&main], &["-static", "-no-pie", "-ldl"]);
    assert_eq!(run(&t, &exe), format!("1\n1 {}\n1 1\n", libc::ENOENT));
}

fn lazy_failure(site: &str) {
    let mut t = TestDir::new();
    let function = match site {
        "ctor" => "static __attribute__((constructor)) void trigger(void)",
        "fini" => "static __attribute__((destructor)) void trigger(void)",
        _ => "void trigger(void)",
    };
    let mut dso_source = format!("extern void unavailable(void); {function} {{ unavailable(); }}");
    let mut dso_flags = vec!["-shared", "-Wl,-soname,failure.so,-z,lazy"];
    if site == "call" {
        dso_source.push_str("\n#include <pthread.h>\nvoid *pthread_reference = (void *)&pthread_create;\n");
        dso_flags.push("-pthread");
    }
    let dso = t.obj("failure.c", &dso_source, &["-fPIC"]);
    link(&t, "failure.so", &[&dso], &dso_flags);
    let code = r#"
#include <dlfcn.h>
int main(void) {
    void *handle = dlopen("failure.so", RTLD_LAZY);
    if (!handle) return 2;
#ifdef CALL_TRIGGER
    void (*trigger)(void) = dlsym(handle, "trigger");
    if (!trigger) return 3;
    trigger();
#endif
    return dlclose(handle);
}
"#;
    let flags = if site == "call" { &["-fPIE", "-DCALL_TRIGGER"][..] } else { &["-fPIE"][..] };
    let main = t.obj("main.c", code, flags);
    let exe = link(&t, "lazy-failure", &[&main], &["-pie", "-ldl", "-Wl,-rpath,$ORIGIN"]);
    let out = Command::new(exe).env_remove("LD_BIND_NOW").env_remove("LD_LIBRARY_PATH").output().unwrap();
    let error = String::from_utf8(out.stderr).unwrap();
    assert_eq!(out.status.code(), Some(127), "{error}");
    assert!(
        error.contains("symbol lookup error:") && error.contains("failure.so: undefined symbol: unavailable"),
        "{error}"
    );
}

#[test]
fn tst_initfinilazyfail() {
    lazy_failure("ctor");
    lazy_failure("fini");
}

#[test]
fn tst_latepthread() {
    lazy_failure("call");
}

#[test]
fn tst_unused_dep() {
    let mut t = TestDir::new();
    let lib = module(&mut t, "trace.so", "int value(void) {return 42;}");
    let main = t.obj("main.c", "int main(void) {return 0;}", &["-fPIE"]);
    let hosted = link(&t, "interp", &[&main], &["-pie"]);
    let headers = bald_test_support_base::elf_tools::readelf_stdout(&["-Wl"], &hosted);
    let loader = headers
        .lines()
        .find_map(|line| line.trim().strip_prefix("[Requesting program interpreter: ")?.strip_suffix(']'))
        .expect("hosted PIE must have an interpreter");
    let out = Command::new(loader)
        .env_clear()
        .env("LD_TRACE_LOADED_OBJECTS", "1")
        .env("LD_DEBUG", "unused")
        .arg(lib)
        .checked_as("run unused dependency trace");
    assert!(out.stdout.is_empty(), "{:?}", String::from_utf8_lossy(&out.stdout));
}
