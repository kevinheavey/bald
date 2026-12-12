//! TLS model selection and loader tests adapted from glibc's ELF suite.
#![cfg(all(target_os = "linux", target_arch = "x86_64", target_env = "gnu"))]

use bald_par::Once;
use bald_test_support_base::elf_core::{TestDir, output_ok};
use bald_test_support_base::elf_libc::{bald_as_ld, glibc_static_available};
use bald_test_support_base::elf_tools::readelf_stdout;
use bald_test_support_drivers::CheckedCommand;
use bald_test_support_dynamic::driver::with_bald;
use bald_test_support_host_tools::skip_unless;
use std::fmt::Write as _;
use std::path::{Path, PathBuf};
use std::process::Command;

fn link(t: &TestDir, name: &str, inputs: &[&Path], flags: &[&str]) -> PathBuf {
    let image = t.path(name);
    output_ok(with_bald("cc", t).args(inputs).args(flags).arg("-o").arg(&image), &format!("link TLS fixture {name}"));
    image
}

fn shared(t: &mut TestDir, name: &str, source: &str, deps: &[&Path]) -> PathBuf {
    let object = t.obj(&format!("{name}.c"), source, &["-fPIC"]);
    let mut inputs = vec![object.as_path()];
    inputs.extend_from_slice(deps);
    link(t, name, &inputs, &["-shared", "-Wl,-rpath,$ORIGIN", &format!("-Wl,-soname,{name}")])
}

fn build_driver(static_driver: bool) -> TestDir {
    let t = TestDir::new();
    let source = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/glibc/tls_loader.rs");
    let mut command = Command::new("rustc");
    command
        .args(["--edition=2024", "-Clinker=cc", "-Clinker-features=-lld"])
        .arg(format!("-Clink-arg=-B{}", bald_as_ld(&t).display()));
    if static_driver {
        command.args(["-Ctarget-feature=+crt-static", "-Crelocation-model=static"]);
    }
    output_ok(command.arg(source).arg("-o").arg(t.path("driver")), "link Rust TLS driver with Bald");
    t
}

fn drive(t: &TestDir, case: &str, static_driver: bool) {
    drive_tunable(t, case, static_driver, "");
}

fn drive_tunable(t: &TestDir, case: &str, static_driver: bool, tunable: &str) {
    static DYNAMIC: Once<TestDir> = Once::new();
    static STATIC: Once<TestDir> = Once::new();
    let cache = if static_driver { &STATIC } else { &DYNAMIC };
    let driver = cache.get_or_init(|| build_driver(static_driver)).path("driver");
    output_ok(
        Command::new(driver)
            .current_dir(t.dir.path())
            .env_remove("LD_LIBRARY_PATH")
            .env("GLIBC_TUNABLES", tunable)
            .arg(case),
        &format!("run glibc tst-tls{case} fixture"),
    );
}

fn tls_models(mode: &str) {
    if mode != "-pie" && !glibc_static_available() {
        eprintln!("skipping static TLS model check: static glibc development files unavailable");
        return;
    }
    let mut t = TestDir::new();
    let source = r#"
#include <stdio.h>
__thread int foo;
__thread int bar __attribute__((tls_model("local-exec")));
#define VIEW(alias, name, mode) extern __thread int alias asm(#name) __attribute__((tls_model(mode)))
VIEW(foo_gd, foo, "global-dynamic");
VIEW(foo_ld, foo, "local-dynamic");
VIEW(foo_ie, foo, "initial-exec");
VIEW(bar_gd, bar, "global-dynamic");
VIEW(bar_ld, bar, "local-dynamic");
VIEW(bar_ie, bar, "initial-exec");
static int same_address(int *a, int *b) {
    asm volatile ("" : "+r"(a), "+r"(b));
    return a == b;
}
int main(void) {
    foo = 1;
    bar = 2;
    printf("%d %d %d %d %d %d\n", foo_ie, bar_ie, foo_ld, bar_ld, foo_gd, bar_gd);
    printf("%d %d %d %d %d %d\n",
           same_address(&foo, &foo_gd), same_address(&foo, &foo_ld), same_address(&foo, &foo_ie),
           same_address(&bar, &bar_gd), same_address(&bar, &bar_ld), same_address(&bar, &bar_ie));
}
"#;
    let pic = if mode == "-static" { "-fno-pic" } else { "-fPIE" };
    let object = t.obj("models.c", source, &[pic]);
    let flags = if mode == "-static" { &["-static", "-no-pie"][..] } else { &[mode][..] };
    let exe = link(&t, "tls-models", &[&object], flags);
    let res = Command::new(exe).checked_as("run TLS model check");
    assert_eq!(res.stdout, b"1 2 1 2 1 2\n1 1 1 1 1 1\n");
}

#[test]
fn tst_tls1() {
    tls_models("-pie");
}

#[test]
fn tst_tls1_static() {
    tls_models("-static-pie");
}

#[test]
fn tst_tls1_static_non_pie() {
    tls_models("-static");
}

#[test]
fn tst_tls3() {
    let mut t = TestDir::new();
    let main = t.obj(
        "main.c",
        r#"
#include <stdio.h>
__thread int foo, bar __attribute__((tls_model("initial-exec")));
__thread int baz __attribute__((tls_model("local-exec")));
int check(int *, int *, int *);
int main(void) {
    foo = 1; bar = 2; baz = 3;
    printf("%d\n", check(&foo, &bar, &baz));
}
"#,
        &["-fPIE"],
    );
    let dso = shared(
        &mut t,
        "models.so",
        r#"
__thread int foo, bar;
extern __thread int baz;
extern __thread int ie_foo asm("foo") __attribute__((tls_model("initial-exec")));
extern __thread int ie_bar asm("bar") __attribute__((tls_model("initial-exec")));
int check(int *a, int *b, int *c) {
    return &foo == a && &ie_foo == a && foo == 1
        && &bar == b && &ie_bar == b && bar == 2
        && &baz == c && baz == 3;
}
"#,
        &[],
    );
    let elf = link(&t, "tls-interposition", &[&main, &dso], &["-pie", "-Wl,-rpath,$ORIGIN"]);
    assert_eq!(output_ok(&mut Command::new(elf), "run TLS interposition fixture").stdout, b"1\n");
}

fn base_module(t: &mut TestDir, name: &str, slot: &str) -> PathBuf {
    let source = format!(
        "__thread int {slot};\nint change(int expected, int *caller) {{\n\
         if ((caller && caller != &{slot}) || {slot} != expected) return 1;\n\
         {slot} = 16; return 0; }}\n"
    );
    shared(t, name, &source, &[])
}

fn tls_symbol(case: &str) {
    let mut t = TestDir::new();
    let base = base_module(&mut t, "base.so", "slot");
    if matches!(case, "7" | "8") {
        shared(
            &mut t,
            "parent.so",
            r#"
extern __thread int slot;
__thread int generation;
int change(int, int *);
int check_parent(void) {
    if (generation++) return 1;
    slot = 42;
    return change(42, &slot) || slot != 16;
}
"#,
            &[&base],
        );
    }
    if case == "8" {
        base_module(&mut t, "second.so", "other");
    }
    drive(&t, case, false);
}

macro_rules! symbol_cases {
    ($($name:ident: $number:literal;)*) => {
        $(
            #[test]
            fn $name() {
                tls_symbol($number);
            }
        )*
    };
}

symbol_cases! {
    tst_tls4: "4";
    tst_tls5: "5";
    tst_tls6: "6";
    tst_tls7: "7";
    tst_tls8: "8";
}

fn two_modules(static_driver: bool) {
    if static_driver && !glibc_static_available() {
        eprintln!("skipping tst-tls9-static: static glibc development files unavailable");
        return;
    }
    let mut t = TestDir::new();
    shared(&mut t, "left.so", "__thread int left;", &[]);
    shared(&mut t, "right.so", "__thread int right;", &[]);
    drive(&t, "9", static_driver);
}

#[test]
fn tst_tls9() {
    two_modules(false);
}

#[test]
fn tst_tls9_static() {
    two_modules(true);
}

#[test]
fn tst_tls13() {
    let mut t = TestDir::new();
    let base = shared(
        &mut t,
        "base.so",
        "__thread int base[2] __attribute__((tls_model(\"initial-exec\"))); int bump(void) {return base[0]++;}",
        &[],
    );
    let parent = shared(
        &mut t,
        "parent.so",
        r#"
__thread int slots[2] __attribute__((tls_model("initial-exec")));
int bump(void);
int check_parent(void) { return bump() + slots[0]++; }
"#,
        &[&base],
    );
    let relocations = readelf_stdout(&["-Wr"], &parent);
    assert!(relocations.contains("R_X86_64_TPOFF64"), "{relocations}");
    drive(&t, "13", false);
}

#[test]
fn tst_tls15() {
    let mut t = TestDir::new();
    shared(
        &mut t,
        "broken.so",
        "extern int missing_tls_test_symbol; int *need_it(void) { return &missing_tls_test_symbol; }",
        &[],
    );
    shared(
        &mut t,
        "request-ie.so",
        "__thread int slot __attribute__((tls_model(\"initial-exec\"))); int check(void) { return slot; }",
        &[],
    );
    drive(&t, "15", false);
}

#[test]
fn tst_tls16() {
    let mut t = TestDir::new();
    shared(&mut t, "base.so", "__thread int slot;", &[]);
    let request = shared(
        &mut t,
        "request-ie.so",
        "extern __thread int slot __attribute__((tls_model(\"initial-exec\"))); int *address(void) {return &slot;}",
        &[],
    );
    let relocations = readelf_stdout(&["-Wr"], &request);
    assert!(relocations.contains("R_X86_64_TPOFF64"), "{relocations}");
    drive(&t, "16", false);
}

#[test]
fn tst_tls17() {
    let mut t = TestDir::new();
    let mut modules = Vec::new();
    let mut declarations = String::new();
    let mut calls = String::from("int check_parent(void) { int bad = 0;\n");
    for index in (0..20).filter(|&index| index != 11) {
        let source = format!("__thread int v{index} = 4; int get{index}(void) {{ return v{index}; }}");
        modules.push(shared(&mut t, &format!("module{index}.so"), &source, &[]));
        writeln!(declarations, "int get{index}(void);").unwrap();
        writeln!(calls, "bad |= get{index}() != 4;").unwrap();
    }
    calls.push_str("return bad; }");
    let deps = modules.iter().map(PathBuf::as_path).collect::<Vec<_>>();
    shared(&mut t, "parent.so", &(declarations + &calls), &deps);
    drive(&t, "17", false);
}

#[test]
fn tst_tls18() {
    let mut t = TestDir::new();
    for index in 0..20 {
        shared(
            &mut t,
            &format!("module{index}.so"),
            "static __thread int value = 4; int check(void) { return *(volatile int *)&value; }",
            &[],
        );
    }
    drive(&t, "18", false);
}

const TUPLE_TYPE: &str = "struct tuple { char a; int b; long long c; };\n";

fn tls_tuple_interposition(duplicate: bool) {
    let mut t = TestDir::new();
    let ie = "__attribute__((tls_model(\"initial-exec\")))";
    let aliases = if duplicate {
        format!("__thread struct tuple shared_gd = {{7,8,9}}; __thread struct tuple {ie} shared_ie = {{13,14,15}};")
    } else {
        format!("extern __thread struct tuple shared_gd; extern __thread struct tuple {ie} shared_ie;")
    };
    let one = format!(
        "{TUPLE_TYPE}{aliases}\n\
         __thread struct tuple own_gd = {{4,5,6}}; __thread struct tuple {ie} own_ie = {{10,11,12}};\n\
         static __thread struct tuple local_gd = {{16,17,18}}; static __thread struct tuple {ie} local_ie = {{19,20,21}};\n\
         void one(struct tuple **out) {{\n\
             out[0]=&own_gd; out[1]=&shared_gd; out[2]=&own_ie;\n\
             out[3]=&shared_ie; out[4]=&local_gd; out[5]=&local_ie; }}"
    );
    let two = format!(
        "{TUPLE_TYPE}\n__thread struct tuple shared_gd = {{22,23,24}};\n\
         __thread struct tuple {ie} shared_ie = {{25,26,27}};\n\
         static __thread struct tuple local_gd = {{28,29,30}}; static __thread struct tuple {ie} local_ie = {{31,32,33}};\n\
         void two(struct tuple **out) {{\n\
             out[0]=&shared_gd; out[1]=&shared_ie; out[2]=&local_gd; out[3]=&local_ie; }}"
    );
    let lib1 = shared(&mut t, "one.so", &one, &[]);
    let lib2 = shared(&mut t, "two.so", &two, &[]);
    let main = t.obj(
        "main.c",
        &format!(
            "{TUPLE_TYPE}{}",
            r#"
#include <stdio.h>
__thread struct tuple local = {1,2,3};
extern __thread struct tuple own_gd, own_ie, shared_gd, shared_ie;
void one(struct tuple **);
void two(struct tuple **);
int main(void) {
    struct tuple *a[6], *b[4];
    one(a); two(b);
    printf("%d %d %d %d %d %d\n", a[0] == &own_gd, a[1] == &shared_gd, a[2] == &own_ie,
           a[3] == &shared_ie, a[1] == b[0], a[3] == b[1]);
    printf("%d %d %lld\n", local.a, local.b, local.c);
    for (int i = 0; i < 6; ++i) printf("%d %d %lld\n", a[i]->a, a[i]->b, a[i]->c);
    for (int i = 2; i < 4; ++i) printf("%d %d %lld\n", b[i]->a, b[i]->b, b[i]->c);
}
"#
        ),
        &["-fPIE"],
    );
    let exe = link(&t, "tls-tuples", &[&main, &lib2, &lib1], &["-pie", "-Wl,-rpath,$ORIGIN"]);
    let out = Command::new(exe).checked_as("run TLS tuple interposition");
    assert_eq!(
        out.stdout,
        b"1 1 1 1 1 1\n1 2 3\n4 5 6\n22 23 24\n10 11 12\n25 26 27\n16 17 18\n19 20 21\n28 29 30\n31 32 33\n"
    );
}

#[test]
fn tst_tls10() {
    tls_tuple_interposition(true);
}

#[test]
fn tst_tls11() {
    tls_tuple_interposition(false);
}

#[test]
fn tst_tls12() {
    let mut t = TestDir::new();
    let provider = shared(
        &mut t,
        "provider.so",
        &format!("{TUPLE_TYPE}__thread struct tuple a1 = {{4,5,6}}, a2 = {{7,8,9}};"),
        &[],
    );
    let consumer = shared(
        &mut t,
        "consumer.so",
        &format!(
            "{TUPLE_TYPE}{}",
            r#"
#include <stdio.h>
extern __thread struct tuple a1;
extern __thread struct tuple a2 __attribute__((tls_model("initial-exec")));
void check(void) { printf("%d %d %lld\n%d %d %lld\n", a1.a,a1.b,a1.c,a2.a,a2.b,a2.c); }
"#
        ),
        &[&provider],
    );
    let relocs = readelf_stdout(&["-Wr"], &consumer);
    assert!(relocs.lines().any(|line| line.contains("R_X86_64_TPOFF64") && line.contains(" a2 ")), "{relocs}");
    let main = t.obj("main.c", "void check(void); int main(void) { check(); return 0; }", &["-fPIE"]);
    let exe = link(&t, "mixed-models", &[&main, &consumer], &["-pie", "-Wl,-rpath,$ORIGIN"]);
    assert_eq!(output_ok(&mut Command::new(exe), "run mixed TLS models").stdout, b"4 5 6\n7 8 9\n");
}

const ALIGNMENT: &str = r#"
#include <stdint.h>
static _Alignas(4096) volatile __thread int tls;
static _Alignas(4096) volatile int ordinary;
static int remainder(void) {
    uintptr_t a = (uintptr_t)&tls, b = (uintptr_t)&ordinary;
    asm volatile ("" : "+r"(a), "+r"(b));
    return (a | b) & 4095;
}
"#;

#[test]
fn tst_tls14() {
    let mut t = TestDir::new();
    let dependency =
        shared(&mut t, "linked.so", &format!("{ALIGNMENT}\nint linked_check(void) {{ return remainder(); }}"), &[]);
    shared(&mut t, "opened.so", &format!("{ALIGNMENT}\nint opened_check(void) {{ return remainder(); }}"), &[]);
    let main = t.obj(
        "main.c",
        &format!(
            "{ALIGNMENT}{}",
            r#"
#include <dlfcn.h>
#include <stdio.h>
int linked_check(void);
int main(void) {
    void *handle = dlopen("opened.so", RTLD_LAZY);
    if (!handle) return 1;
    int (*opened_check)(void) = dlsym(handle, "opened_check");
    if (!opened_check) return 2;
    printf("%d %d %d\n", remainder(), linked_check(), opened_check());
    return dlclose(handle);
}
"#
        ),
        &["-fPIE"],
    );
    let exe = link(&t, "tls-aligned", &[&main, &dependency], &["-pie", "-Wl,-rpath,$ORIGIN", "-ldl"]);
    assert_eq!(output_ok(&mut Command::new(exe), "run linked and dlopened TLS alignment").stdout, b"0 0 0\n");
}

const ALIGNMENTS: [usize; 6] = [4, 16, 4096, 4, 16, 4096];
const TEMPLATE: [i32; 6] = [1, 2, 4, 0, 0, 0];

fn tls_symbols(module: &str, definition: bool) -> String {
    let mut source = String::new();
    for (index, (&alignment, &value)) in ALIGNMENTS.iter().zip(&TEMPLATE).enumerate() {
        if definition {
            let initializer = if value == 0 { String::new() } else { format!(" = {value}") };
            writeln!(source, "_Alignas({alignment}) __thread int {module}_{index}{initializer};").unwrap();
        } else {
            writeln!(source, "extern __thread int {module}_{index};").unwrap();
        }
    }
    source
}

fn tls_aligned_static(external: bool) {
    skip_unless!(
        glibc_static_available(),
        "skipping static TLS alignment check: static glibc development files unavailable"
    );
    let mut t = TestDir::new();
    let mut source = String::from("#include <stdint.h>\n#include <stdio.h>\n");
    source.push_str(&tls_symbols("local", !external));
    source.push_str("int main(void) {\n");
    for (index, alignment) in ALIGNMENTS.iter().enumerate() {
        writeln!(
            source,
            "printf(\"%lu %d\\n\", (unsigned long)((uintptr_t)&local_{index} % {alignment}), local_{index});"
        )
        .unwrap();
    }
    source.push_str("return 0; }");
    let main = t.obj("main.c", &source, &["-fPIE"]);
    let definition = external.then(|| t.obj("data.c", &tls_symbols("local", true), &["-fPIE"]));
    let inputs = std::iter::once(main.as_path()).chain(definition.as_deref()).collect::<Vec<_>>();
    let exe = link(&t, "tls-static-aligned", &inputs, &["-static-pie"]);
    assert_eq!(
        output_ok(&mut Command::new(exe), "run static TLS alignment check").stdout,
        b"0 1\n0 2\n0 4\n0 0\n0 0\n0 0\n"
    );
}

#[test]
fn tst_tlsalign_static() {
    tls_aligned_static(false);
}

#[test]
fn tst_tlsalign_extern_static() {
    tls_aligned_static(true);
}

fn tls_address_views() -> String {
    let mut addresses = String::new();
    for module in ["main_tls", "left_tls", "right_tls"] {
        for index in 0..6 {
            write!(addresses, "&{module}_{index}, ").unwrap();
        }
    }
    addresses
}

fn tls_cross_module(dialect: &str) {
    let mut t = TestDir::new();
    let addresses = tls_address_views();
    let declarations =
        ["main_tls", "left_tls", "right_tls"].into_iter().map(|module| tls_symbols(module, false)).collect::<String>();
    let mut dsos = Vec::new();
    for side in ["left", "right"] {
        let source = format!(
            "{declarations}\n{}\n#include <string.h>\nvoid {side}_addresses(int **out) {{\n\
             int *p[] = {{ {addresses} }}; memcpy(out, p, sizeof p); }}",
            tls_symbols(&format!("{side}_tls"), true)
        );
        let object = t.obj(&format!("{side}.c"), &source, &["-fPIC", dialect]);
        let dso = link(&t, &format!("{side}.so"), &[&object], &["-shared", &format!("-Wl,-soname,{side}.so")]);
        let relocations = readelf_stdout(&["-Wr"], &dso);
        let relocation = if dialect == "-mtls-dialect=gnu2" { "R_X86_64_TLSDESC" } else { "R_X86_64_DTPMOD64" };
        assert!(relocations.contains(relocation), "{relocations}");
        dsos.push(dso);
    }
    let source = format!(
        "#include <stdint.h>\n#include <pthread.h>\n#include <stdlib.h>\n\
         {declarations}\n{}\nvoid left_addresses(int **); void right_addresses(int **);\n\
         static void *worker(void *arg) {{ int *p[] = {{ {addresses} }};\n{}",
        tls_symbols("main_tls", true),
        r#"
    int *left[18], *right[18];
    const int align[] = {4,16,4096,4,16,4096};
    const int template[] = {1,2,4,0,0,0};
    int base = (int)(intptr_t)arg * 32;
    for (int i = 0; i < 18; ++i) {
        if ((uintptr_t)p[i] % align[i % 6] || *p[i] != template[i % 6]) abort();
        *p[i] = base + i;
    }
    left_addresses(left);
    right_addresses(right);
    for (int i = 0; i < 18; ++i)
        if (p[i] != left[i] || p[i] != right[i] || *p[i] != base + i) abort();
    return 0;
}
int main(void) {
    pthread_t threads[16];
    for (int round = 0; round < 50; ++round) {
        for (intptr_t n = 0; n < 16; ++n)
            if (pthread_create(&threads[n], 0, worker, (void *)n)) return 1;
        if (round == 0) worker((void *)16);
        for (int n = 0; n < 16; ++n)
            if (pthread_join(threads[n], 0)) return 2;
    }
    return 0;
}
"#
    );
    let main = t.obj("main.c", &source, &["-fPIE", dialect]);
    let exe = link(&t, "tls-threads", &[&main, &dsos[0], &dsos[1]], &["-pie", "-pthread", "-Wl,-rpath,$ORIGIN"]);
    Command::new(exe).checked_as("run TLS alignment and isolation across modules and threads");
}

#[test]
fn tst_tls22() {
    tls_cross_module("-mtls-dialect=gnu");
}

#[test]
fn tst_tls22_gnu2() {
    tls_cross_module("-mtls-dialect=gnu2");
}

fn tls_slot(t: &mut TestDir, name: &str, size: usize, model: &str, dialect: &str) {
    let source = format!(
        "__thread int slot[{size}] __attribute__((tls_model(\"{model}\")));\n\
         int bump(void) {{return ++slot[0];}}\n\
         int reset(void) {{return slot[0] = 0;}}",
    );
    let object = t.obj(&format!("{name}.c"), &source, &["-fPIC", dialect, "-O2"]);
    let soname = format!("-Wl,-soname,{name}");
    let image = link(t, name, &[&object], &["-shared", "-Wl,--no-as-needed", &soname, "-lc"]);
    let expected = match (model, dialect) {
        ("initial-exec", _) => "R_X86_64_TPOFF64",
        (_, "-mtls-dialect=gnu2") => "R_X86_64_TLSDESC",
        _ => "R_X86_64_DTPMOD64",
    };
    let relocs = readelf_stdout(&["-Wr"], &image);
    assert!(relocs.contains(expected), "{relocs}");
}

#[test]
fn tst_tls19() {
    let mut t = TestDir::new();
    let a = shared(
        &mut t,
        "initial.so",
        "static __thread int slot __attribute__((tls_model(\"initial-exec\")))=666; int first(void){return slot;}",
        &[],
    );
    let b = shared(
        &mut t,
        "local.so",
        "static __thread int slot __attribute__((tls_model(\"local-dynamic\")))=42; int second(void){return slot;}",
        &[],
    );
    shared(
        &mut t,
        "entry.so",
        "int first(void), second(void); int verify(void) {return first()!=666 || second()!=42;}",
        &[&a, &b],
    );
    drive(&t, "tls19", false);
}

fn initial_exec_case(namespaces: bool) {
    let mut t = TestDir::new();
    tls_slot(&mut t, "dynamic0.so", 2048, "global-dynamic", "-mtls-dialect=gnu");
    for index in 0..2 {
        tls_slot(&mut t, &format!("initial{index}.so"), 96, "initial-exec", "-mtls-dialect=gnu");
    }
    tls_slot(&mut t, "too-large.so", 4096, "initial-exec", "-mtls-dialect=gnu");
    drive(&t, if namespaces { "initial-exec-namespaces" } else { "initial-exec" }, false);
}

#[test]
fn tst_tls_ie() {
    initial_exec_case(false);
}

#[test]
fn tst_tls_ie_dlmopen() {
    initial_exec_case(true);
}

#[test]
fn tst_tls_manydynamic() {
    let mut t = TestDir::new();
    for index in 0..32 {
        tls_slot(&mut t, &format!("dynamic{index}.so"), 512, "global-dynamic", "-mtls-dialect=gnu");
    }
    drive(&t, "many-dynamic", false);
}

#[test]
fn tst_tls21() {
    let mut t = TestDir::new();
    tls_slot(&mut t, "dynamic0.so", 1024, "global-dynamic", "-mtls-dialect=gnu");
    drive(&t, "concurrent", false);
}

fn dynamic_first_access(dialect: &str, tunable: &str) {
    let mut t = TestDir::new();
    tls_slot(&mut t, "dynamic0.so", 1024, "global-dynamic", dialect);
    drive_tunable(&t, "first-access", false, tunable);
}

#[test]
fn tst_tls23() {
    dynamic_first_access("-mtls-dialect=gnu", "");
}

fn reuse_tls_id(dialect: &str) {
    let mut t = TestDir::new();
    for index in 0..4 {
        tls_slot(&mut t, &format!("dynamic{index}.so"), 1024, "global-dynamic", dialect);
    }
    drive(&t, "reuse-id", false);
}

#[test]
fn tst_tls20() {
    reuse_tls_id("-mtls-dialect=gnu");
}

#[test]
fn tst_tlsgap() {
    reuse_tls_id("-mtls-dialect=gnu2");
}

#[test]
fn tst_gnu2_tls1() {
    let mut t = TestDir::new();
    let library = t.obj(
        "slot.c",
        r#"
extern __thread int external;
static __thread int local = 2;
int *get_external(void) {return &external;}
int *get_local(void) {return &local;}
void change(void) {external = 3; local = 4;}
"#,
        &["-fPIC", "-mtls-dialect=gnu2"],
    );
    let dso = link(&t, "slots.so", &[&library], &["-shared", "-Wl,-soname,slots.so"]);
    let relocs = readelf_stdout(&["-Wr"], &dso);
    assert!(relocs.matches("R_X86_64_TLSDESC").count() >= 2, "{relocs}");
    let main = t.obj(
        "main.c",
        r#"
__thread int external = 1;
int *get_external(void), *get_local(void);
void change(void);
int main(void) {
    int *ex = get_external(), *local = get_local();
    if (ex != &external || *ex != 1 || *local != 2) return 1;
    change();
    return *ex != 3 || *local != 4 || get_external() != ex || get_local() != local;
}
"#,
        &["-fPIE"],
    );
    let exe = link(&t, "gnu2", &[&main, &dso], &["-pie", "-Wl,-rpath,$ORIGIN"]);
    Command::new(exe).checked_as("verify GNU2 TLS reads and writes");
}

macro_rules! tls_first_access {
    ($($test:ident: $tunable:literal;)*) => {
        $(
            #[test]
            fn $test() {
                dynamic_first_access("-mtls-dialect=gnu2", $tunable);
            }
        )*
    };
}

tls_first_access! {
    tst_gnu2_tls2: "";
    tst_gnu2_tls2_x86_noxsave: "glibc.cpu.hwcaps=-XSAVE";
    tst_gnu2_tls2_x86_noxsavec: "glibc.cpu.hwcaps=-XSAVEC";
    tst_gnu2_tls2_x86_noxsavexsavec: "glibc.cpu.hwcaps=-XSAVE,-XSAVEC";
}

fn reject_tls_executable(pie: bool) {
    let mut t = TestDir::new();
    let main = t.obj(
        "unopenable.c",
        "__thread int marker = 42; int main(void) {return marker != 42;}",
        &[if pie { "-fPIE" } else { "-fno-pie" }],
    );
    link(&t, "executable", &[&main], &[if pie { "-pie" } else { "-no-pie" }]);
    tls_slot(&mut t, "dynamic0.so", 1024, "global-dynamic", "-mtls-dialect=gnu");
    drive(&t, "reject-executable", false);
}

#[test]
fn tst_dlopen_tlsmodid() {
    reject_tls_executable(false);
}

#[test]
fn tst_dlopen_tlsmodid_pie() {
    reject_tls_executable(true);
}

fn preserve_tls(dlopen: bool, audit: bool) {
    let mut t = TestDir::new();
    let state = shared(
        &mut t,
        "state.so",
        r#"
#include <dlfcn.h>

static __thread int state = 1;
static int initialized;

__attribute__((constructor)) static void setup(void) {++initialized;}
__attribute__((noinline)) static int get_state(void) {return state;}

int verify_reopen(void) {
    if (initialized != 1 || get_state() != 1) return 1;
    const int *address = &state;
    state = 2;
    void *handle = dlopen("$ORIGIN/state.so", RTLD_NOW);
    if (!handle || initialized != 1 || get_state() != 2 || address != &state) return 2;
    if (dlclose(handle) || get_state() != 2) return 3;
    return 0;
}
"#,
        &[],
    );
    let mut main = r#"
#include <ctype.h>
#include <dlfcn.h>
#include <stdio.h>
int main(void) {
    void *group = dlopen("$ORIGIN/state.so", RTLD_NOW);
    if (!group) {fputs(dlerror(), stderr); return 1;}
    int (*verify)(void) = dlsym(group, "verify_reopen");
    if (!verify || verify() || dlclose(group)) return 2;
    return isupper('@') != 0;
}
"#;
    let mut inputs = Vec::new();
    if !dlopen {
        main = r#"
#include <ctype.h>
int verify_reopen(void);
int main(void) {return verify_reopen() || isupper('@') != 0;}
"#;
        inputs.push(state.as_path());
    }
    let object = t.obj("main.c", main, &["-fPIC", "-fno-builtin"]);
    inputs.insert(0, &object);
    let exe = link(&t, "reinit", &inputs, &["-pie", "-Wl,--no-as-needed,-rpath,$ORIGIN", "-ldl"]);
    let mut cmd = Command::new(exe);
    cmd.env_remove("LD_LIBRARY_PATH").env_remove("LD_AUDIT");
    if audit {
        let module = shared(
            &mut t,
            "auditor.so",
            r#"
#define _GNU_SOURCE
#include <link.h>
#include <stdio.h>
#include <string.h>
unsigned int la_version(unsigned int v) {return v;}
unsigned int la_objopen(struct link_map *map, Lmid_t id, uintptr_t *cookie) {
    if (strstr(map->l_name, "state.so")) dprintf(2, "state opened\n");
    return 0;
}
"#,
            &[],
        );
        cmd.env("LD_AUDIT", module);
    }
    let output = output_ok(&mut cmd, "preserve existing TLS state across a nested dlopen");
    assert_eq!(output.stderr, if audit { &b"state opened\n"[..] } else { b"" });
}

#[test]
fn tst_dlopen_tlsreinit1() {
    preserve_tls(true, false);
}

#[test]
fn tst_dlopen_tlsreinit2() {
    preserve_tls(false, false);
}

#[test]
fn tst_dlopen_tlsreinit3() {
    preserve_tls(true, true);
}

#[test]
fn tst_dlopen_tlsreinit4() {
    preserve_tls(false, true);
}

#[test]
fn tst_tls_surplus() {
    let mut t = TestDir::new();
    let library = t.obj(
        "surplus.c",
        r#"
__thread volatile unsigned char reserve[1664] __attribute__((tls_model("initial-exec")));
int probe(void) {return ++reserve[0] + ++reserve[1663];}
"#,
        &["-fPIC"],
    );
    link(&t, "surplus.so", &[&library], &["-shared", "-nostdlib", "-Wl,-soname,surplus.so"]);
    let source = t.obj(
        "main.c",
        r#"
#include <dlfcn.h>
#include <stdio.h>
int main(void) {
    void *handle = dlopen("$ORIGIN/surplus.so", RTLD_NOW);
    if (!handle) {fputs(dlerror(), stderr); return 1;}
    int (*probe)(void) = dlsym(handle, "probe");
    if (!probe || probe() != 2) return 2;
    return dlclose(handle);
}
"#,
        &["-fPIE"],
    );
    let exe = link(&t, "surplus", &[&source], &["-pie", "-ldl"]);
    Command::new(exe).env_remove("GLIBC_TUNABLES").checked_as("allocate at least 1664 bytes of surplus static TLS");
}

#[test]
fn tst_tls_tp_offset() {
    let mut t = TestDir::new();
    let main = t.obj(
        "offset.c",
        r#"
#define _GNU_SOURCE
#include <link.h>
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
static volatile __thread unsigned char slot __attribute__((tls_model("initial-exec"))) = 42;
static int observe(struct dl_phdr_info *info, size_t size, void *data) {
    if (info->dlpi_name[0]) return 0;
    for (unsigned i = 0; i < info->dlpi_phnum; ++i) {
        if (info->dlpi_phdr[i].p_type != PT_TLS) continue;
        uintptr_t base = (uintptr_t)info->dlpi_tls_data;
        uintptr_t pointer = (uintptr_t)__builtin_thread_pointer();
        uintptr_t address = (uintptr_t)&slot;
        if (base && address >= base && address - base < info->dlpi_phdr[i].p_memsz
                 && address < pointer && pointer == (uintptr_t)pthread_self())
            *(uintptr_t *)data = pointer - address;
    }
    return 1;
}
static uintptr_t offset(void) {
    uintptr_t value = 0;
    dl_iterate_phdr(observe, &value);
    return value;
}
static void *worker(void *expected) {
    return slot == 42 && offset() == *(uintptr_t *)expected ? expected : NULL;
}
int main(void) {
    uintptr_t expected = offset();
    if (!expected || slot != 42) return 1;
    slot = 43;
    pthread_t thread;
    void *result;
    if (pthread_create(&thread, NULL, worker, &expected) || pthread_join(thread, &result)) return 2;
    if (result != &expected || slot != 43) return 3;
    puts("thread pointer offsets");
    return 0;
}
"#,
        &["-fPIE"],
    );
    let image = link(&t, "offset", &[&main], &["-pie", "-pthread"]);
    assert_eq!(
        output_ok(&mut Command::new(image), "check per-thread PT_TLS placement").stdout,
        b"thread pointer offsets\n"
    );
}

#[test]
fn tst_x86_64_tls_1() {
    let mut t = TestDir::new();
    let main = t.obj(
        "wide.c",
        r#"
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
static volatile __thread uint64_t tls_word;
static pthread_key_t key;
static const uint64_t values[] = {(1ULL << 57) - 1, UINT64_MAX};
static void *worker(void *check) {
    if (tls_word || pthread_getspecific(key)) return NULL;
    for (int i = 0; i < 2; ++i) {
        tls_word = values[i];
        if (tls_word != values[i]) return NULL;
        if (pthread_setspecific(key, (void *)(uintptr_t)values[i])) return NULL;
        if ((uintptr_t)pthread_getspecific(key) != values[i]) return NULL;
    }
    return check;
}
int main(void) {
    pthread_t thread;
    void *result;
    int check;
    if (pthread_key_create(&key, NULL)) return 1;
    if (worker(&check) != &check) return 2;
    if (pthread_create(&thread, NULL, worker, &check) || pthread_join(thread, &result) || result != &check) return 3;
    if (tls_word != UINT64_MAX || (uintptr_t)pthread_getspecific(key) != UINT64_MAX) return 4;
    puts("full-width TLS");
    return pthread_key_delete(key);
}
"#,
        &["-fPIE", "-O2"],
    );
    let image = link(&t, "wide", &[&main], &["-pie", "-pthread"]);
    assert_eq!(
        output_ok(&mut Command::new(image), "round-trip full-width TLS and TSD words").stdout,
        b"full-width TLS\n"
    );
}

#[test]
fn tst_gnu2_tls2_amx() {
    let mut t = TestDir::new();
    tls_slot(&mut t, "dynamic0.so", 2048, "global-dynamic", "-mtls-dialect=gnu2");
    let main = t.obj(
        "amx.c",
        r#"
#define _GNU_SOURCE
#include <asm/prctl.h>
#include <dlfcn.h>
#include <immintrin.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/syscall.h>
#include <unistd.h>

struct config {
    uint8_t palette, start, padding[14];
    uint16_t columns[16];
    uint8_t rows[16];
} __attribute__((aligned(64)));

static int active;
static unsigned allocations;
extern void *__libc_malloc(size_t);
void *malloc(size_t size) {
    if (active) {
        ++allocations;
        _tile_zero(2);
    }
    return __libc_malloc(size);
}

int main(void) {
    if (syscall(SYS_arch_prctl, ARCH_REQ_XCOMP_PERM, 18) != 0) return 77;
    void *handle = dlopen("$ORIGIN/dynamic0.so", RTLD_NOW);
    if (!handle) return 1;
    int (*bump)(void) = dlsym(handle, "bump");
    if (!bump) return 2;
    struct config state = {.palette = 1, .columns = {[2] = 64}, .rows = {[2] = 16}};
    unsigned char source[1024], target[1024];
    for (unsigned i = 0; i < sizeof source; ++i) source[i] = (i ^ 73) & 255;
    _tile_loadconfig(&state);
    _tile_loadd(2, source, 64);
    active = 1;
    int result = bump();
    active = 0;
    _tile_stored(2, target, 64);
    _tile_release();
    if (result != 1) return 3;
    if (!allocations) return 4;
    if (memcmp(source, target, sizeof source)) return 5;
    puts("AMX preserved");
    return dlclose(handle);
}
"#,
        &["-fPIE", "-mamx-tile", "-O1"],
    );
    let image = link(&t, "amx", &[&main], &["-pie", "-rdynamic", "-ldl"]);
    let run =
        |image: &Path| Command::new(image).env("GLIBC_TUNABLES", "glibc.rtld.optional_static_tls=0").output().unwrap();
    let out = run(&image);
    if out.status.code() == Some(77) {
        eprintln!("skipping AMX TLS descriptor check: kernel tile permission unavailable");
        return;
    }
    // Keeping the tiles across the descriptor's slow path is the loader's
    // `_dl_tlsdesc_dynamic` work (older glibc releases skip it), not the linker's: the
    // same program linked by the system linker shows whether this loader
    // does it. Where it does not, Bald's link must fail the check alike.
    let reference = t.path("reference");
    std::fs::create_dir_all(&reference).unwrap();
    let module = t.path("dynamic0.so.o");
    Command::new("cc")
        .arg(&module)
        .args(["-shared", "-Wl,--no-as-needed", "-Wl,-soname,dynamic0.so", "-lc", "-o"])
        .arg(reference.join("dynamic0.so"))
        .checked_as("reference link of dynamic0.so");
    let reference_image = reference.join("amx");
    Command::new("cc")
        .arg(&main)
        .args(["-pie", "-rdynamic", "-ldl", "-o"])
        .arg(&reference_image)
        .checked_as("reference link of amx");
    let expected = run(&reference_image);
    if !expected.status.success() {
        eprintln!("this loader does not preserve AMX tiles in TLS descriptors: {:?}", expected.status);
        assert_eq!(out.status.code(), expected.status.code(), "{}", String::from_utf8_lossy(&out.stderr));
        return;
    }
    assert!(out.status.success(), "{:?}: {}", out.status, String::from_utf8_lossy(&out.stderr));
    assert_eq!(out.stdout, b"AMX preserved\n");
}

#[test]
fn tst_recursive_tls() {
    // glibc 2.41 behaviour: a GNU ld 2.44 link fails it alike on glibc 2.39.
    skip_unless!(bald_test_support_dynamic::loader_probe::glibc_at_least(2, 41));
    let mut t = TestDir::new();
    for index in 0..16 {
        tls_slot(&mut t, &format!("dynamic{index}.so"), 1024, "global-dynamic", "-mtls-dialect=gnu");
    }
    let interposer = shared(
        &mut t,
        "allocator.so",
        r#"
#include <stddef.h>
static __thread volatile unsigned malloc_counter __attribute__((tls_model("global-dynamic")));
extern void *__libc_malloc(size_t);
static int track;
void set_tracking(void) {track = 1;}
unsigned count_allocations(void) {return malloc_counter;}
void *malloc(size_t size) {
    if (track) ++malloc_counter;
    return __libc_malloc(size);
}
"#,
        &[],
    );
    let main = t.obj(
        "recursive.c",
        r#"
#include <dlfcn.h>
#include <stdio.h>
void set_tracking(void);
unsigned count_allocations(void);
int main(void) {
    void *handles[16];
    set_tracking();
    for (int i = 0; i < 16; ++i) {
        char name[40];
        snprintf(name, sizeof name, "$ORIGIN/dynamic%d.so", i);
        handles[i] = dlopen(name, RTLD_NOW);
        if (!handles[i]) {fputs(dlerror(), stderr); return 1;}
        int (*bump)(void) = dlsym(handles[i], "bump");
        if (!bump || bump() != 1) return 2;
    }
    if (!count_allocations()) return 3;
    for (int i = 15; i >= 0; --i) if (dlclose(handles[i])) return 4;
    puts("allocator TLS accessed");
    return 0;
}
"#,
        &["-fPIE"],
    );
    let executable = link(&t, "recursive", &[&main, &interposer], &["-pie", "-Wl,-rpath,$ORIGIN", "-ldl"]);
    assert_eq!(
        output_ok(&mut Command::new(executable), "access TLS from an interposed allocator").stdout,
        b"allocator TLS accessed\n"
    );
}
