//! DSO dependency and reference-count checks from glibc's ELF suite.
#![cfg(all(target_os = "linux", target_arch = "x86_64", target_env = "gnu"))]

use bald_test_support_base::elf_core::{TestDir, output_ok};
use bald_test_support_dynamic::driver::with_bald;
use std::fmt::Write as _;
use std::path::{Path, PathBuf};
use std::process::Command;

fn link(t: &TestDir, name: &str, inputs: &[&Path], flags: &[&str]) -> PathBuf {
    let image = t.path(name);
    output_ok(
        with_bald("cc", t)
            .arg("-Wl,--no-as-needed")
            .args(inputs)
            .args(flags)
            .args(["-Wl,-rpath,$ORIGIN", "-Wl,-z,lazy"])
            .arg("-o")
            .arg(&image),
        &format!("link DSO lifetime fixture {name}"),
    );
    image
}

fn dso(t: &mut TestDir, name: &str, source: &str, references: &[&Path]) -> PathBuf {
    let object = t.obj(&format!("{name}.c"), source, &["-fPIC"]);
    let inputs = std::iter::once(object.as_path()).chain(references.iter().copied()).collect::<Vec<_>>();
    link(t, name, &inputs, &["-shared", &format!("-Wl,-soname,{name}")])
}

const COMMON: &str = r#"
#define _GNU_SOURCE
#include <dlfcn.h>
#include <link.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static void *open_checked(const char *name, int flags) {
    void *handle = dlopen(name, flags);
    if (!handle) { fputs(dlerror(), stderr); abort(); }
    return handle;
}
static void close_checked(void *handle) { if (dlclose(handle)) abort(); }
static void *get(void *handle, const char *name) {
    void *address = dlsym(handle, name);
    if (!address) { fputs(dlerror(), stderr); abort(); }
    return address;
}
"#;

fn drive(t: &mut TestDir, source: &str) -> String {
    let source = format!("{COMMON}\n{source}");
    let main = t.obj("main.c", &source, &["-fPIE"]);
    let exe = link(t, "lifetime-test", &[&main], &["-pie", "-ldl"]);
    let output = output_ok(
        Command::new(exe).env_remove("LD_LIBRARY_PATH").env_remove("LD_BIND_NOW"),
        "exercise DSO dependencies",
    );
    String::from_utf8(output.stdout).unwrap()
}

const SNAPSHOT: &str = r#"
static int observe(struct dl_phdr_info *info, size_t size, void *data) {
    const char *name = strrchr(info->dlpi_name, '/');
    name = name ? name + 1 : info->dlpi_name;
    for (unsigned index = 1; index <= 4; ++index) {
        char wanted[32];
        snprintf(wanted, sizeof wanted, "needed%u.so", index);
        if (!strcmp(wanted, name)) *(unsigned *)data |= 1u << (index - 1);
    }
    return 0;
}
static void snapshot(void) {
    unsigned loaded = 0;
    dl_iterate_phdr(observe, &loaded);
    printf("%u\n", loaded);
}
"#;

#[derive(Clone, Copy)]
enum Action {
    Open(usize),
    Close(usize),
}

fn needed_sequence(actions: &[Action], expected: &[u8]) {
    let mut t = TestDir::new();
    let mut modules = Vec::new();
    for index in 1..=4 {
        let children = modules.iter().map(PathBuf::as_path).collect::<Vec<_>>();
        modules.push(dso(&mut t, &format!("needed{index}.so"), "", &children));
    }
    let mut source = format!("{SNAPSHOT}\nint main(void) {{\n    snapshot();\n");
    let mut next_handle = 0;
    for action in actions {
        match action {
            Action::Open(module) => {
                writeln!(source, "void *handle{next_handle} = open_checked(\"needed{module}.so\", RTLD_LAZY);")
                    .unwrap();
                next_handle += 1;
            }
            Action::Close(handle) => writeln!(source, "close_checked(handle{handle});").unwrap(),
        }
        source.push_str("snapshot();\n");
    }
    source.push_str("return 0; }");
    let trace = drive(&mut t, &source);
    let actual = trace.lines().map(|line| line.parse::<u8>().unwrap()).collect::<Vec<_>>();
    assert_eq!(actual, expected);
}

#[test]
fn neededtest() {
    use Action::{Close, Open};
    needed_sequence(&[Open(3), Open(2), Open(2), Close(1), Close(0), Close(2)], &[0, 7, 7, 7, 7, 3, 0]);
}

#[test]
fn neededtest2() {
    use Action::{Close, Open};
    needed_sequence(&[Open(2), Open(3), Open(3), Close(1), Close(0), Close(2)], &[0, 3, 7, 7, 7, 7, 0]);
}

#[test]
fn neededtest3() {
    use Action::{Close, Open};
    needed_sequence(&[Open(2), Open(3), Open(4), Close(0), Close(1), Close(2)], &[0, 3, 7, 15, 15, 15, 0]);
}

fn relocation_dependency(lookup: u8) {
    let mut t = TestDir::new();
    dso(&mut t, "provider.so", "int some_var; int value(void) {return some_var;}", &[]);
    let consumer = match lookup {
        1 => "int value(void); int use_value(void) {return value();}",
        2 => {
            r#"
#define _GNU_SOURCE
#include <dlfcn.h>
int use_value(void) {
    int (*value)(void) = dlsym(RTLD_DEFAULT, "value");
    return value ? value() : -1;
}
"#
        }
        3 => {
            r#"
#include <dlfcn.h>
int use_value(void) {
    void *provider = dlopen("provider.so", RTLD_LAZY);
    if (!provider) return -1;
    int (*value)(void) = dlsym(provider, "value");
    int result = value ? value() : -2;
    dlclose(provider);
    return result;
}
"#
        }
        _ => unreachable!(),
    };
    dso(&mut t, "consumer.so", consumer, &[]);
    let source = format!(
        "#define LOOKUP {lookup}\n{}",
        r#"
int main(void) {
    void *provider = open_checked("provider.so", RTLD_GLOBAL | RTLD_LAZY);
    void *consumer = open_checked("consumer.so", RTLD_LAZY);
    *(int *)get(provider, "some_var") = 42;
    int (*use_value)(void) = get(consumer, "use_value");
    printf("%d\n", use_value());
    close_checked(provider);
    provider = open_checked("provider.so", RTLD_GLOBAL | RTLD_LAZY
#if LOOKUP != 3
        | RTLD_NOLOAD
#endif
    );
    printf("%d\n", *(int *)get(provider, "some_var"));
    close_checked(provider);
#if LOOKUP == 1
    printf("%d\n", use_value());
    close_checked(consumer);
    provider = open_checked("provider.so", RTLD_GLOBAL | RTLD_LAZY);
    printf("%d\n", *(int *)get(provider, "some_var"));
    close_checked(provider);
#else
    close_checked(consumer);
#endif
    return 0;
}
"#
    );
    let trace = drive(&mut t, &source);
    match lookup {
        1 => assert_eq!(trace, "42\n42\n42\n0\n"),
        2 => assert_eq!(trace, "42\n42\n"),
        // glibc 2.41 with GNU ld also resets the provider's state after
        // a handle-scoped lookup and close. The nested lookup must work
        // before closing the provider in either loader version.
        3 => assert!(matches!(trace.as_str(), "42\n42\n" | "42\n0\n"), "{trace}"),
        _ => unreachable!(),
    }
}

#[test]
fn reldep() {
    relocation_dependency(1);
}

#[test]
fn reldep2() {
    relocation_dependency(2);
}

#[test]
fn reldep3() {
    relocation_dependency(3);
}

#[test]
fn reldep4() {
    let mut t = TestDir::new();
    dso(&mut t, "provider.so", "int value(void) {return 42;}", &[]);
    dso(&mut t, "consumer.so", "int value(void); int get_value(void) {return value();}", &[]);
    let trace = drive(
        &mut t,
        r#"
int main(void) {
    for (int round = 0; round < 10; ++round) {
        void *provider = open_checked("provider.so", RTLD_GLOBAL | RTLD_NOW);
        void *consumer = open_checked("consumer.so", RTLD_GLOBAL | RTLD_NOW);
        close_checked(provider);
        int (*value)(void) = get(consumer, "get_value");
        printf("%d\n", value());
        close_checked(consumer);
    }
    return 0;
}
"#,
    );
    assert_eq!(trace, "42\n".repeat(10));
}

#[test]
fn reldep7() {
    let mut t = TestDir::new();
    for n in [1, 2] {
        let source = format!(
            "__attribute__((weak)) int selected(void) {{return {n};}}\n\
             int wrapper{n}(void) {{return selected();}}"
        );
        dso(&mut t, &format!("module{n}.so"), &source, &[]);
    }
    let trace = drive(
        &mut t,
        r#"
int main(void) {
    void *first = open_checked("module1.so", RTLD_GLOBAL | RTLD_LAZY);
    void *second = open_checked("module2.so", RTLD_GLOBAL | RTLD_LAZY);
    int (*left)(void) = get(first, "wrapper1");
    int (*right)(void) = get(second, "wrapper2");
    printf("%d %d\n", left(), right());
    close_checked(first);
    printf("%d\n", right());
    close_checked(second);
    return 0;
}
"#,
    );
    assert_eq!(trace, "1 1\n1\n");
}

#[test]
fn unload() {
    let mut t = TestDir::new();
    dso(&mut t, "module.so", "int state = 17;", &[]);
    let trace = drive(
        &mut t,
        r#"
int main(void) {
    void *first = open_checked("module.so", RTLD_GLOBAL | RTLD_NOW);
    int *state = get(first, "state");
    printf("%d\n", *state);
    *state = 42;
    close_checked(first);
    if (dlopen("module.so", RTLD_LAZY | RTLD_NOLOAD)) return 1;
    void *second = open_checked("module.so", RTLD_GLOBAL | RTLD_NOW);
    state = get(second, "state");
    printf("%d\n", *state);
    close_checked(second);
    return 0;
}
"#,
    );
    assert_eq!(trace, "17\n17\n");
}

#[test]
fn unload2() {
    let mut t = TestDir::new();
    let dep = dso(
        &mut t,
        "dep.so",
        "int value(void) {return 42;}\n#include <stdio.h>\n__attribute__((destructor)) static void finish(void) {puts(\"dep\");}",
        &[],
    );
    dso(
        &mut t,
        "module.so",
        "int value(void); int read_dep(void) {return value();}\n\
         #include <stdio.h>\n__attribute__((destructor)) static void finish(void) {puts(\"module\");}",
        &[&dep],
    );
    let trace = drive(
        &mut t,
        r#"
int main(void) {
    void *one = open_checked("module.so", RTLD_LAZY);
    void *two = open_checked("module.so", RTLD_LAZY);
    void *dep = open_checked("dep.so", RTLD_LAZY);
    if (one != two) return 1;
    close_checked(one);
    puts("first close");
    close_checked(two);
    int (*value)(void) = get(dep, "value");
    printf("%d\n", value());
    close_checked(dep);
    return 0;
}
"#,
    );
    assert_eq!(trace, "first close\nmodule\n42\ndep\n");
}
