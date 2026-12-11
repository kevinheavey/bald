//! Runtime symbol identity checks adapted from the glibc ELF suite.
#![cfg(all(target_os = "linux", target_arch = "x86_64", target_env = "gnu"))]

use bald_test_support_base::elf_core::{TestDir, output_ok};
use bald_test_support_base::elf_tools::readelf_stdout;
use bald_test_support_dynamic::driver::{compile_with, with_bald};
use std::fmt::Write as _;
use std::path::{Path, PathBuf};
use std::process::Command;

fn link(t: &TestDir, name: &str, driver: &str, objects: &[&Path], flags: &[&str]) -> PathBuf {
    let image = t.path(name);
    output_ok(
        with_bald(driver, t)
            .current_dir(t.dir.path())
            .args(objects)
            .args(flags)
            .arg("-Wl,-rpath,$ORIGIN")
            .arg("-o")
            .arg(&image),
        &format!("link runtime symbol fixture {name}"),
    );
    image
}

fn c_program(t: &mut TestDir, source: &str, deps: &[&Path]) -> PathBuf {
    let obj = t.obj("main.c", source, &["-fPIE"]);
    let inputs = std::iter::once(obj.as_path()).chain(deps.iter().copied()).collect::<Vec<_>>();
    link(t, "program", "cc", &inputs, &["-pie", "-ldl"])
}

fn run(exe: &Path) -> String {
    let output = output_ok(Command::new(exe).env_remove("LD_LIBRARY_PATH"), "run runtime symbol fixture");
    String::from_utf8(output.stdout).unwrap()
}

fn check_unique(image: &Path, symbol: &str) {
    let symbols = readelf_stdout(&["--dyn-syms", "-W"], image);
    assert!(symbols.lines().any(|line| line.contains(" UNIQUE ") && line.ends_with(symbol)), "{symbols}");
}

fn unique_pair(t: &mut TestDir) -> (PathBuf, PathBuf) {
    let mut images = Vec::new();
    for (name, getter) in [
        ("left.so", "int *address(void) { return &unique_slot; }"),
        ("right.so", "int match_slot(int *external) { return external == &unique_slot && *external == 1; }"),
    ] {
        let source = format!(
            r#"
__asm__(".pushsection .data\n"
        ".globl unique_slot\n"
        ".type unique_slot,@gnu_unique_object\n"
        ".p2align 2\nunique_slot: .long 1\n.size unique_slot, 4\n"
        ".popsection\n");
extern int unique_slot;
{getter}
"#
        );
        let obj = t.obj(&format!("{name}.c"), &source, &["-fPIC"]);
        let so = link(t, name, "cc", &[&obj], &["-shared", &format!("-Wl,-soname,{name}")]);
        check_unique(&so, "unique_slot");
        images.push(so);
    }
    (images.remove(0), images.remove(0))
}

#[test]
fn tst_unique1() {
    let mut t = TestDir::new();
    unique_pair(&mut t);
    let exe = c_program(
        &mut t,
        r#"
#include <dlfcn.h>
#include <stdio.h>
#include <sys/mman.h>
int main(void) {
    for (int round = 0; round < 2; ++round) {
        const char *first = round ? "right.so" : "left.so";
        const char *second = round ? "left.so" : "right.so";
        void *a = dlopen(first, RTLD_LOCAL | RTLD_LAZY);
        void *b = dlopen(second, RTLD_LOCAL | RTLD_LAZY);
        if (!a || !b) return 1;
        int *(*address)(void) = dlsym(round ? b : a, "address");
        int (*match_slot)(int *) = dlsym(round ? a : b, "match_slot");
        if (!address || !match_slot) return 2;
        printf("%d\n", match_slot(address()));
        if (dlclose(b) || dlclose(a)) return 3;
        if (!round) {
            // Keep an unrelated mapping between load orders.
            if (mmap(0, 16 * 1024 * 1024, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0) == MAP_FAILED)
                return 4;
        }
    }
    return 0;
}
"#,
        &[],
    );
    assert_eq!(run(&exe), "1\n1\n");
}

#[test]
fn tst_unique2() {
    let mut t = TestDir::new();
    let (left, _right) = unique_pair(&mut t);
    let exe = c_program(
        &mut t,
        r#"
#include <dlfcn.h>
#include <stdio.h>
extern int unique_slot;
int main(void) {
    unique_slot = 1;
    void *h = dlopen("right.so", RTLD_LOCAL | RTLD_LAZY);
    if (!h) return 1;
    int (*match_slot)(int *) = dlsym(h, "match_slot");
    if (!match_slot) return 2;
    printf("%d\n", match_slot(&unique_slot));
    return dlclose(h);
}
"#,
        &[&left],
    );
    assert_eq!(run(&exe), "1\n");
}

#[test]
fn tst_unique3() {
    let t = TestDir::new();
    let decl = "template<typename T> struct Slot { static int value; };\n";
    let entry = compile_with(
        &t,
        "g++",
        &["-fPIE"],
        "main.cc",
        &format!(
            "{decl}{}",
            r#"
#include <cstdio>
#include <dlfcn.h>
extern template struct Slot<char>;
int update();
static int initial = Slot<char>::value;
int main() {
    std::printf("%d %d\n", Slot<char>::value++, initial);
    std::printf("%d\n", update());
    void *lib = dlopen("opened.so", RTLD_LAZY);
    if (!lib) return 1;
    int (*view)() = reinterpret_cast<int (*)()>(dlsym(lib, "view"));
    if (!view) return 2;
    std::printf("%d\n", view());
    return dlclose(lib);
}
"#
        ),
    );
    let startup = compile_with(
        &t,
        "g++",
        &["-fPIC", "-fgnu-unique"],
        "startup.cc",
        &format!(
            "{decl}template<typename T> int Slot<T>::value = 1;\n\
             static int initial = Slot<char>::value;\n\
             int update() {{ return initial == 1 ? Slot<char>::value++ : -1; }}"
        ),
    );
    let opened = compile_with(
        &t,
        "g++",
        &["-fPIC", "-fgnu-unique"],
        "opened.cc",
        &format!(
            "{decl}template<typename T> int Slot<T>::value;\n\
             extern \"C\" int view() {{return Slot<char>::value;}}"
        ),
    );
    let dso = link(&t, "startup.so", "g++", &[&startup], &["-shared", "-Wl,-soname,startup.so"]);
    let other = link(&t, "opened.so", "g++", &[&opened], &["-shared", "-Wl,-soname,opened.so"]);
    check_unique(&dso, "_ZN4SlotIcE5valueE");
    check_unique(&other, "_ZN4SlotIcE5valueE");
    let exe = link(&t, "unique", "g++", &[&entry, &dso], &["-pie", "-ldl"]);
    assert_eq!(run(&exe), "1 1\n2\n3\n");
}

#[test]
fn tst_unique4() {
    let t = TestDir::new();
    let declaration = "template<int N> struct Slot { static int i; static const int j; };\n";
    let mut provider = declaration.to_owned();
    let mut main = format!("#include <cstdio>\n{declaration}");
    let mut array = String::new();
    for index in 1..=24 {
        writeln!(provider, "template<> int Slot<{index}>::i = {index};").unwrap();
        writeln!(main, "extern template struct Slot<{index}>;").unwrap();
        write!(array, "Slot<{index}>::i,").unwrap();
    }
    provider.push_str("template<> const int Slot<1>::j = -1;");
    writeln!(
        main,
        "static int observed[] = {{{array}}};\n\
         int main() {{for (int value : observed) std::printf(\"%d \", value); std::printf(\"\\n%d\\n\", Slot<1>::j);}}"
    )
    .unwrap();
    let dep = compile_with(&t, "g++", &["-fPIC"], "dep.cc", &provider);
    let dso = link(&t, "values.so", "g++", &[&dep], &["-shared", "-Wl,-soname,values.so"]);
    let obj = compile_with(&t, "g++", &["-fPIE"], "main.cc", &main);
    let exe = link(&t, "unique-templates", "g++", &[&obj, &dso], &["-pie"]);
    let values = run(&exe).split_whitespace().map(|s| s.parse::<i32>().unwrap()).collect::<Vec<_>>();
    assert_eq!(values, (1..=24).chain([-1]).collect::<Vec<_>>());
}

fn soname_move(at_link_time: bool) {
    let mut t = TestDir::new();
    let moved = t.obj("moved.c", "int moved_function(void) { return 17; }", &["-fPIC"]);
    std::fs::write(t.path("moved.map"), "SONAME_MOVE { global: moved_function; local: *; };").unwrap();
    let second =
        link(&t, "second.so", "cc", &[&moved], &["-shared", "-Wl,-soname,second.so,--version-script=moved.map"]);
    let mut stub = None;
    if at_link_time {
        stub = Some(link(
            &t,
            "link-only.so",
            "cc",
            &[&moved],
            &["-shared", "-Wl,-soname,first.so,--version-script=moved.map"],
        ));
    }
    let retained = t.obj("first.c", "int retained(void) { return 42; }", &["-fPIC"]);
    std::fs::write(t.path("retained.map"), "SONAME_MOVE { global: retained; local: *; };").unwrap();
    link(
        &t,
        "first.so",
        "cc",
        &[&retained],
        &["-shared", "-Wl,-soname,first.so,--version-script=retained.map,--no-as-needed", "-L.", "-l:second.so"],
    );
    let exe = if let Some(stub) = stub {
        let exe = c_program(
            &mut t,
            "#include <stdio.h>\nint moved_function(void);\nint main(void) { printf(\"%d\\n\", moved_function()); }",
            &[&stub],
        );
        let versions = readelf_stdout(&["-WV"], &exe);
        assert!(versions.contains("File: first.so") && versions.contains("SONAME_MOVE"), "{versions}");
        exe
    } else {
        c_program(
            &mut t,
            r#"
#define _GNU_SOURCE
#include <dlfcn.h>
#include <stdio.h>
int main(void) {
    void *h = dlopen("first.so", RTLD_NOW);
    if (!h) return 1;
    int (*default_sym)(void) = dlsym(h, "moved_function");
    int (*version_sym)(void) = dlvsym(h, "moved_function", "SONAME_MOVE");
    if (!default_sym || !version_sym || default_sym != version_sym) return 2;
    printf("%d\n", version_sym());
    return dlclose(h);
}
"#,
            &[],
        )
    };
    assert!(second.is_file());
    assert_eq!(run(&exe), "17\n");
}

#[test]
fn tst_sonamemove_link() {
    soname_move(true);
}

#[test]
fn tst_sonamemove_dlopen() {
    soname_move(false);
}

#[test]
fn tst_addr1() {
    let mut t = TestDir::new();
    let exe = c_program(
        &mut t,
        r#"
#define _GNU_SOURCE
#include <dlfcn.h>
#include <stdio.h>
int main(void) {
    Dl_info info;
    if (!dladdr(&printf, &info) || !info.dli_sname) return 1;
    puts(info.dli_sname);
    return 0;
}
"#,
        &[],
    );
    let symbol = run(&exe);
    assert!(matches!(symbol.as_str(), "printf\n" | "_IO_printf\n"), "{symbol}");
}
