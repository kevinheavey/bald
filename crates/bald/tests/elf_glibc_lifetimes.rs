//! DSO dependency and reference-count checks from glibc's ELF suite.
#![cfg(all(target_os = "linux", target_arch = "x86_64", target_env = "gnu"))]

use bald_test_support_base::elf_core::{TestDir, output_ok};
use bald_test_support_drivers::CheckedCommand;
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
    let output = Command::new(exe)
        .env_remove("LD_LIBRARY_PATH")
        .env_remove("LD_BIND_NOW")
        .checked_as("exercise DSO dependencies");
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

fn reload_group(keep_leaf: bool) {
    let mut t = TestDir::new();
    let leaf = dso(&mut t, "leaf.so", "int foo(int); int bar(int x) {return foo(x-4);}", &[]);
    let parent = dso(&mut t, "parent.so", "int foo(int x) {return x*2;}", &[&leaf]);
    dso(&mut t, "left.so", "int left;", &[&parent]);
    dso(&mut t, "right.so", "int right;", &[&parent]);
    let keep_leaf = u8::from(keep_leaf);
    let source = format!(
        r#"
int main(void) {{
    int flags = RTLD_GLOBAL | RTLD_NOW;
    void *left = open_checked("left.so", flags);
    void *right = open_checked("right.so", flags);
    void *kept = {keep_leaf} ? open_checked("leaf.so", flags) : NULL;
    close_checked(right);
    close_checked(left);
    void *parent = open_checked("parent.so", flags);
    void *leaf = open_checked("leaf.so", flags);
    int (*bar)(int) = get(leaf, "bar");
    printf("%d\n", bar(16));
    close_checked(leaf);
    close_checked(parent);
    if (kept) close_checked(kept);
    return 0;
}}
"#
    );
    assert_eq!(drive(&mut t, &source), "24\n");
}

#[test]
fn unload3() {
    reload_group(false);
}

#[test]
fn unload5() {
    reload_group(true);
}

#[test]
fn unload4() {
    let mut t = TestDir::new();
    let three =
        dso(&mut t, "three.so", "int add_six(int x) {return x+6;} int combine(int x) {return add_six(x/2)*2;}", &[]);
    let four = dso(&mut t, "four.so", "int unused;", &[]);
    let two = dso(
        &mut t,
        "two.so",
        "int add_six(int x) {return x+9;} int combine(int x) {return add_six(x)*4;}",
        &[&four, &three],
    );
    dso(&mut t, "one.so", "int combine(int); int foo(int x) {return combine(x/2)+8;}", &[&two, &three]);
    let result = drive(
        &mut t,
        r#"
int main(void) {
    void *first = open_checked("one.so", RTLD_LAZY);
    int (*foo)(int) = get(first, "foo");
    printf("%d\n", foo(10));
    close_checked(first);
    void *third = open_checked("three.so", RTLD_LAZY);
    int (*combine)(int) = get(third, "combine");
    printf("%d\n", combine(10));
    close_checked(third);
    return 0;
}
"#,
    );
    assert_eq!(result, "64\n22\n");
}

#[test]
fn unload7() {
    let mut t = TestDir::new();
    let base = dso(
        &mut t,
        "base.so",
        "#include <dlfcn.h>\nint probe(void) {return dlsym(RTLD_DEFAULT, \"missing_probe\") == 0;}",
        &[],
    );
    dso(&mut t, "dep.so", "int dependent;", &[&base]);
    assert_eq!(
        drive(
            &mut t,
            r#"
int main(void) {
    void *first = open_checked("$ORIGIN/base.so", RTLD_LAZY);
    int (*probe)(void) = get(first, "probe");
    printf("%d\n", probe());
    close_checked(open_checked("$ORIGIN/dep.so", RTLD_LAZY));
    printf("%d\n", probe());
    close_checked(first);
    return 0;
}
"#
        ),
        "1\n1\n"
    );
}

#[test]
fn unload8() {
    let mut t = TestDir::new();
    let deepest = dso(
        &mut t,
        "bottom.so",
        r#"
#include <stdio.h>
#include <stdlib.h>
#include <dlfcn.h>
static void end(void) {puts("bottom exit");}
int bottom(void) {
    if (!dlopen("$ORIGIN/middle.so", RTLD_LAZY)) return -1;
    return atexit(end);
}
"#,
        &[],
    );
    let middle = dso(&mut t, "middle.so", "int bottom(void); int middle(void) {return bottom();}", &[&deepest]);
    dso(&mut t, "top.so", "int middle(void); int run(void) {return middle();}", &[&middle]);
    dso(&mut t, "unrelated.so", "int unrelated;", &[]);
    assert_eq!(
        drive(
            &mut t,
            r#"
int main(void) {
    void *first = open_checked("$ORIGIN/top.so", RTLD_LAZY);
    close_checked(open_checked("$ORIGIN/unrelated.so", RTLD_LAZY));
    int (*run)(void) = get(first, "run");
    printf("%d\n", run());
    close_checked(first);
    return 0;
}
"#
        ),
        "0\nbottom exit\n"
    );
}

#[test]
fn reldep5() {
    let mut t = TestDir::new();
    let first = dso(&mut t, "first.so", "int value(void) {return 42;}", &[]);
    dso(&mut t, "second.so", "int value(void); int verify(void) {return value();}", &[&first]);
    assert_eq!(
        drive(
            &mut t,
            r#"
int main(void) {
    void *first = open_checked("first.so", RTLD_LAZY);
    void *second = open_checked("second.so", RTLD_LAZY);
    int (*verify)(void) = get(second, "verify");
    printf("%d\n", verify());
    close_checked(first);
    printf("%d\n", verify());
    close_checked(second);
    return 0;
}
"#
        ),
        "42\n42\n"
    );
}

#[test]
fn reldep8() {
    let mut t = TestDir::new();
    let one =
        dso(&mut t, "one.so", "#include <stdio.h>\nvoid prepare(void) {} void finish(void) {puts(\"one\");}", &[]);
    let two = dso(
        &mut t,
        "two.so",
        "void finish(void), prepare(void); \
         __attribute__((constructor)) static void begin(void) {prepare();} \
         __attribute__((destructor)) static void end(void) {finish();}",
        &[],
    );
    dso(&mut t, "three.so", "int chain;", &[&one, &two]);
    let trace = drive(&mut t, r#"int main(void) {close_checked(open_checked("three.so", RTLD_NOW)); puts("closed");}"#);
    assert_eq!(trace, "one\nclosed\n");
}

#[test]
fn neededtest4() {
    let mut t = TestDir::new();
    let common = dso(&mut t, "needed1.so", "int common(void) {return 11;}", &[]);
    let missing = dso(&mut t, "needed2.so", "int optional(void) {return 31;}", &[]);
    let removed = t.path("needed2.removed");
    dso(
        &mut t,
        "needed3.so",
        "int common(void), optional(void); int sum(void) {return common()+optional();}",
        &[&common, &missing],
    );
    let trace = drive(
        &mut t,
        &format!(
            r#"{SNAPSHOT}
int main(void) {{
    void *resident = open_checked("needed1.so", RTLD_NOW);
    snapshot();
    void *group = open_checked("needed3.so", RTLD_NOW);
    int (*sum)(void) = get(group, "sum");
    if (sum() != 42) return 1;
    snapshot();
    close_checked(group);
    snapshot();
    if (rename("$BAD", "$REMOVED")) return 2;
    void *bad = dlopen("needed3.so", RTLD_NOW);
    const char *error = dlerror();
    if (bad || !error || !strstr(error, "needed2.so")) return 3;
    snapshot();
    void *again = open_checked("needed1.so", RTLD_NOW);
    int (*common)(void) = get(again, "common");
    if (common() != 11 || again != resident) return 4;
    close_checked(again);
    close_checked(resident);
    snapshot();
    return 0;
}}
"#
        )
        .replace("$BAD", missing.to_str().unwrap())
        .replace("$REMOVED", removed.to_str().unwrap()),
    );
    assert_eq!(trace, "1\n7\n1\n1\n0\n");
}

#[test]
fn loadfail() {
    let mut t = TestDir::new();
    for i in 1..=5 {
        dso(&mut t, &format!("module{i}.so"), &format!("int value{i} = {i};"), &[]);
    }
    dso(&mut t, "fail.so", "int absent(void); int fail(void) {return absent();}", &[]);
    let trace = drive(
        &mut t,
        r#"
int main(void) {
    void *h[5];
    char name[32];
    for (int i = 0; i < 5; ++i) {
        snprintf(name, sizeof name, "module%d.so", i + 1);
        h[i] = open_checked(name, RTLD_NOW | RTLD_GLOBAL);
    }
    if (dlopen("fail.so", RTLD_NOW | RTLD_GLOBAL)) return 1;
    const char *message = dlerror();
    if (!message || !strstr(message, "undefined symbol: absent")) return 2;
    for (int i = 4; i >= 0; --i) {
        snprintf(name, sizeof name, "value%d", i + 1);
        if (*(int *)get(h[i], name) != i + 1) return 3;
        close_checked(h[i]);
    }
    puts("rolled back");
    return 0;
}
"#,
    );
    assert_eq!(trace, "rolled back\n");
}

#[test]
fn loadtest() {
    let mut t = TestDir::new();
    for i in 0..6 {
        dso(
            &mut t,
            &format!("module{i}.so"),
            &format!("int first(void) {{return {i};}} int second(void) {{return {i}+10;}}"),
            &[],
        );
    }
    let result = drive(
        &mut t,
        r#"
int main(void) {
    void *modules[6] = {NULL};
    unsigned state = 1;
    for (int iteration = 0; iteration < 1000; ++iteration) {
        state = 1664525u * state + 1013904223u;
        unsigned index = (state >> 16) % 6;
        char name[32];
        snprintf(name, sizeof name, "module%u.so", index);
        if (modules[index]) {
            close_checked(modules[index]);
            modules[index] = NULL;
            if (dlopen(name, RTLD_LAZY | RTLD_NOLOAD)) return 1;
        } else {
            int flags = state & 1 ? RTLD_NOW : RTLD_LAZY;
            if (state & 2) flags |= RTLD_GLOBAL;
            modules[index] = open_checked(name, flags);
            int (*first)(void) = get(modules[index], "first");
            int (*second)(void) = get(modules[index], "second");
            if (first() != index || second() != index + 10) return 2;
        }
    }
    for (int j = 0; j < 6; ++j)
        if (modules[j]) close_checked(modules[j]);
    puts("1000");
    return 0;
}
"#,
    );
    assert_eq!(result, "1000\n");
}

#[test]
fn tst_global1() {
    let mut t = TestDir::new();
    dso(&mut t, "provider.so", "int value(void) {return 42;}", &[]);
    dso(&mut t, "consumer.so", "int value(void); int call(void) {return value();}", &[]);
    let result = drive(
        &mut t,
        r#"
int main(void) {
    void *provider = open_checked("$ORIGIN/provider.so", RTLD_GLOBAL | RTLD_LAZY);
    void *consumer = open_checked("$ORIGIN/consumer.so", RTLD_NOW | RTLD_GLOBAL);
    close_checked(provider);
    int (*call)(void) = get(consumer, "call");
    printf("%d\n", call());
    close_checked(consumer);
    return 0;
}
"#,
    );
    assert_eq!(result, "42\n");
}

#[test]
fn tst_thrlock() {
    let mut t = TestDir::new();
    let result = drive(
        &mut t,
        r#"
#include <pthread.h>
static void *worker(void *unused) {
    for (int i = 0; i < 20; ++i) {
        void *handle = open_checked("libm.so.6", RTLD_LAZY);
        double (*func)(double) = get(handle, "sin");
        if (func(0.0) != 0.0) abort();
        close_checked(handle);
    }
    return NULL;
}
int main(void) {
    pthread_t threads[10];
    for (int i = 0; i < 10; ++i)
        if (pthread_create(&threads[i], NULL, worker, NULL)) return 1;
    for (int i = 0; i < 10; ++i)
        if (pthread_join(threads[i], NULL)) return 2;
    puts("joined");
    return 0;
}
"#,
    );
    assert_eq!(result, "joined\n");
}

#[test]
fn circleload1() {
    let mut t = TestDir::new();
    for bad in [false, true] {
        let prefix = if bad { "bad" } else { "good" };
        let leaf = dso(
            &mut t,
            &format!("{prefix}3.so"),
            "int first(void), second(void); int third(void) {return 3;} int back(void) {return first()+second();}",
            &[],
        );
        let middle = if bad {
            "int third(void); void absent(void); int second(void) {absent(); return third();}"
        } else {
            "int third(void); int second(void) {return third();}"
        };
        let middle = dso(&mut t, &format!("{prefix}2.so"), middle, &[&leaf]);
        dso(&mut t, &format!("{prefix}1.so"), "int second(void); int first(void) {return second();}", &[&middle]);
    }
    let output = drive(
        &mut t,
        r#"
static int loaded(const char *name) {
    void *handle = dlopen(name, RTLD_NOLOAD | RTLD_LAZY);
    if (!handle) return 0;
    close_checked(handle);
    return 1;
}
int main(void) {
    for (int flags = RTLD_LAZY; flags <= RTLD_NOW; ++flags) {
        void *good = open_checked("good1.so", flags);
        int (*value)(void) = get(good, "first");
        int (*back)(void) = get(good, "back");
        if (value() != 3 || back() != 6 || !loaded("good2.so") || !loaded("good3.so")) return 1;
        close_checked(good);
        if (loaded("good1.so") || loaded("good2.so") || loaded("good3.so")) return 2;
        void *bad = dlopen("bad1.so", flags);
        if (flags == RTLD_NOW) {
            const char *error = dlerror();
            if (bad || !error || !strstr(error, "undefined symbol: absent")) return 3;
        } else {
            if (!bad || !loaded("bad2.so") || !loaded("bad3.so")) return 4;
            close_checked(bad);
        }
        if (loaded("bad1.so") || loaded("bad2.so") || loaded("bad3.so")) return 5;
    }
    puts("scope released");
    return 0;
}
"#,
    );
    assert_eq!(output, "scope released\n");
}

fn link_nodelete(t: &mut TestDir, file: &str, source: &str) -> PathBuf {
    let object = t.obj(&format!("{file}.c"), source, &["-fPIC"]);
    link(t, file, &[&object], &["-shared", &format!("-Wl,-z,nodelete,-soname,{file}")])
}

#[test]
fn nodelete2() {
    let mut t = TestDir::new();
    let pinned = link_nodelete(
        &mut t,
        "pinned.so",
        "#include <stdio.h>\nvoid value(void); static __attribute__((destructor)) void end(void) {value(); puts(\"pinned\");}",
    );
    let provider = dso(&mut t, "provider.so", "#include <stdio.h>\nvoid value(void) {puts(\"provider\");}", &[]);
    dso(&mut t, "top.so", "int top;", &[&provider, &pinned]);
    let result = drive(
        &mut t,
        r#"
int main(void) {
    void *handle = open_checked("top.so", RTLD_NOW);
    close_checked(handle);
    puts("top closed");
    close_checked(open_checked("pinned.so", RTLD_NOW | RTLD_NOLOAD));
    return 0;
}
"#,
    );
    assert_eq!(result, "top closed\nprovider\npinned\n");
}

#[test]
fn tst_nodelete() {
    let mut t = TestDir::new();
    let source = "int undefined(void); int invoke(void) {return undefined();}";
    dso(&mut t, "explicit.so", source, &[]);
    link_nodelete(&mut t, "flagged.so", source);
    let unique = t.obj(
        "binding.s",
        r#"
.data
.globl unique_slot
.type unique_slot,@gnu_unique_object
unique_slot: .long 42
.size unique_slot,.-unique_slot
.section .note.GNU-stack,"",@progbits
"#,
        &[],
    );
    let code = t.obj(
        "unique.c",
        "extern int unique_slot; int undefined(void); int invoke(void) {return unique_slot + undefined();}",
        &["-fPIC"],
    );
    link(&t, "unique.so", &[&unique, &code], &["-shared", "-Wl,-soname,unique.so"]);
    let output = drive(
        &mut t,
        r#"
int main(void) {
    const char *names[] = {"explicit.so", "flagged.so", "unique.so"};
    for (int i = 0; i < 3; ++i) {
        if (dlopen(names[i], RTLD_NOW | (i == 0 ? RTLD_NODELETE : 0))) return 1;
        const char *error = dlerror();
        if (!error || !strstr(error, "undefined symbol: undefined")) return 2;
        if (dlopen(names[i], RTLD_NOLOAD | RTLD_LAZY)) return 3;
    }
    puts("rolled back");
    return 0;
}
"#,
    );
    assert_eq!(output, "rolled back\n");
}

#[test]
fn tst_nodelete2() {
    let mut t = TestDir::new();
    link_nodelete(&mut t, "failed.so", "int missing(void); int call(void) {return missing();}");
    let output = drive(
        &mut t,
        r#"
int main(void) {
    void *thread = open_checked("libpthread.so.0", RTLD_LAZY);
    if (dlopen("failed.so", RTLD_NOW)) return 1;
    const char *error = dlerror();
    if (!error || !strstr(error, "undefined symbol: missing")) return 2;
    close_checked(thread);
    puts("closed");
    return 0;
}
"#,
    );
    assert_eq!(output, "closed\n");
}

#[test]
fn tst_nodelete_dlclose() {
    let mut t = TestDir::new();
    let main_dso = dso(
        &mut t,
        "primary.so",
        r#"
#include <dlfcn.h>
#include <stdio.h>
#include <stdlib.h>
static void *plugin;
int reference(void) {return 42;}
int start(void) {
    plugin = dlopen("$ORIGIN/plugin.so", RTLD_NOW | RTLD_LOCAL | RTLD_NODELETE);
    if (!plugin) return 1;
    int (*call)(void) = dlsym(plugin, "call");
    return !call || call() != 42;
}
__attribute__((destructor)) static void end(void) {
    puts("primary destructor");
    if (!plugin || dlclose(plugin)) abort();
}
"#,
        &[],
    );
    dso(
        &mut t,
        "plugin.so",
        r#"
#include <stdio.h>
int reference(void);
int call(void) {return reference();}
__attribute__((destructor)) static void end(void) {puts("plugin destructor");}
"#,
        &[&main_dso],
    );
    let object = t.obj(
        "main.c",
        "#include <stdio.h>\nint start(void); int main(void) {if(start()) return 1; puts(\"started\"); return 0;}",
        &["-fPIE"],
    );
    let exe = link(&t, "nodelete-dlclose", &[&object, &main_dso], &["-pie", "-ldl"]);
    let out = Command::new(exe).checked_as("close a NODELETE plugin after its destructor runs");
    assert_eq!(out.stdout, b"started\nplugin destructor\nprimary destructor\n");
}

fn failed_nodelete_group(unrelated: bool) {
    let mut t = TestDir::new();
    let missing = dso(&mut t, "missing.so", "int required;", &[]);
    let pinned = link_nodelete(&mut t, "pinned.so", "int pinned_value(void) {return 42;}");
    let valid = dso(&mut t, "valid.so", "int pinned_value(void); int call(void) {return pinned_value();}", &[&pinned]);
    dso(&mut t, "unrelated.so", "int unrelated;", &[]);
    dso(&mut t, "broken.so", "int unused;", &[&valid, &missing]);
    std::fs::remove_file(missing).unwrap();
    let result = drive(
        &mut t,
        &format!(
            "#define UNRELATED {}\n{}",
            u8::from(unrelated),
            r#"
int main(void) {
    if (dlsym(RTLD_DEFAULT, "pinned_value")) return 1;
    if (dlopen("broken.so", RTLD_LAZY)) return 2;
    const char *error = dlerror();
    if (!error || !strstr(error, "missing.so")) return 3;
    if (UNRELATED) {
        close_checked(open_checked("unrelated.so", RTLD_NOW));
    } else {
        void *valid = open_checked("valid.so", RTLD_NOW);
        int (*call)(void) = get(valid, "call");
        if (call() != 42) return 4;
        close_checked(valid);
        close_checked(open_checked("pinned.so", RTLD_LAZY | RTLD_NOLOAD));
        if (dlsym(RTLD_DEFAULT, "pinned_value")) return 5;
        void *global = open_checked("pinned.so", RTLD_NOW | RTLD_GLOBAL);
        int (*pinned)(void) = get(RTLD_DEFAULT, "pinned_value");
        if (pinned() != 42) return 6;
        close_checked(global);
    }
    puts("rollback complete");
    return 0;
}
"#
        ),
    );
    assert_eq!(result, "rollback complete\n");
}

#[test]
fn tst_dlopenfail() {
    failed_nodelete_group(false);
}

#[test]
fn tst_dlopenfail_2() {
    failed_nodelete_group(true);
}

#[test]
fn reldep6() {
    let mut t = TestDir::new();
    let one = dso(
        &mut t,
        "first.so",
        "static int value = 41; int *const address = &value; int **slot_address(void) {return (int **)&address;}",
        &[],
    );
    dso(&mut t, "second.so", "extern int *const address; int *read_value(void) {return address;}", &[&one]);
    let result = drive(
        &mut t,
        r#"
int main(void) {
    void *one = open_checked("first.so", RTLD_NOW);
    void *two = open_checked("second.so", RTLD_NOW);
    int **(*slot_address)(void) = get(one, "slot_address");
    int *(*read_value)(void) = get(two, "read_value");
    int *address = *slot_address();
    if (read_value() != address || *address != 41) return 1;
    close_checked(one);
    if (read_value() != address || *read_value() != 41) return 2;
    ++*read_value();
    printf("%d\n", *address);
    close_checked(two);
    return 0;
}
"#,
    );
    assert_eq!(result, "42\n");
}

#[test]
fn tst_dlmopen_dlerror() {
    let mut t = TestDir::new();
    dso(&mut t, "namespace.so", "int value(void) {return 42;}", &[]);
    let result = drive(
        &mut t,
        r#"
int main(void) {
    void *base = open_checked("namespace.so", RTLD_NOW);
    void *other = dlmopen(LM_ID_NEWLM, "namespace.so", RTLD_NOW);
    if (!other || base == other) return 1;
    for (int i = 0; i < 4; ++i) {
        if (dlsym(other, "absent_namespace_symbol")) return 2;
        const char *error = dlerror();
        if (!error || !strstr(error, "absent_namespace_symbol") || dlerror()) return 3;
        int (*base_value)(void) = get(base, "value");
        int (*other_value)(void) = get(other, "value");
        if (base_value == other_value || base_value() != 42 || other_value() != 42 || dlerror()) return 4;
    }
    close_checked(other);
    close_checked(base);
    puts("namespace errors verified");
    return 0;
}
"#,
    );
    assert_eq!(result, "namespace errors verified\n");
}
