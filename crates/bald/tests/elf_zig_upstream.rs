//! Linux ELF cases from Zig's test/link/linux.zig, expressed as C and assembly
//! inputs so Cargo can test Bald directly with the system ELF toolchain.

#![cfg(all(target_os = "linux", target_arch = "x86_64", target_env = "gnu"))]

use bald_test_support_base::elf_core::TestDir;
use bald_test_support_base::elf_libc::glibc_static_available;
use bald_test_support_base::elf_tools::readelf_stdout;
use bald_test_support_drivers::CheckedCommand;
use bald_test_support_dynamic::driver::with_bald;
use std::path::{Path, PathBuf};
use std::process::Command;

fn link(t: &TestDir, output: &str, inputs: &[&Path], flags: &[&str]) -> PathBuf {
    let output = t.path(output);
    with_bald("cc", t)
        .current_dir(t.dir.path())
        .args(flags)
        .args(inputs)
        .arg("-o")
        .arg(&output)
        .checked_as("link Zig ELF fixture");
    output
}

fn run(t: &TestDir, exe: &Path) -> Vec<u8> {
    Command::new(exe)
        .current_dir(t.dir.path())
        .env("LD_LIBRARY_PATH", t.dir.path())
        .checked_as("run Zig ELF fixture")
        .stdout
}

fn symbol<'a>(table: &'a str, name: &str) -> Vec<&'a str> {
    table
        .lines()
        .find_map(|line| {
            let fields: Vec<_> = line.split_whitespace().collect();
            (fields.len() >= 8 && fields[7] == name).then_some(fields)
        })
        .unwrap_or_else(|| panic!("missing {name} in {table}"))
}

#[test]
fn merge_visibility() {
    let mut t = TestDir::new();
    let definitions = t.compile("data.c", "int plain = 1, protected = 2, hidden = 3, mixed = 4;", &["-fPIC"]);
    let references = t.compile(
        "refs.s",
        r#"
.data
.globl pointers
pointers: .quad plain, protected, hidden, mixed, mixed
.protected protected, mixed
.hidden hidden
.section .note.GNU-stack,"",@progbits
"#,
        &[],
    );
    t.compile("hidden.s", ".hidden mixed\n.data\n.quad mixed\n.section .note.GNU-stack,\"\",@progbits\n", &[]);
    let input_symbols = readelf_stdout(&["-Ws"], &definitions);
    assert_eq!(symbol(&input_symbols, "mixed")[5], "DEFAULT");
    assert_eq!(symbol(&readelf_stdout(&["-Ws"], &references), "mixed")[5], "PROTECTED");

    let library = t.link_ok(&["-shared"]);
    let exported = readelf_stdout(&["--dyn-syms", "-W"], &library);
    assert_eq!(symbol(&exported, "plain")[5], "DEFAULT");
    assert_eq!(symbol(&exported, "protected")[5], "PROTECTED");
    let all = readelf_stdout(&["-Ws"], &library);
    for name in ["hidden", "mixed"] {
        assert_eq!(symbol(&all, name)[4], "LOCAL");
        assert!(!exported.split_whitespace().any(|field| field == name), "{exported}");
    }
    let relocs = readelf_stdout(&["-Wr"], &library);
    assert!(relocs.lines().any(|line| line.contains("R_X86_64_64") && line.contains(" plain ")), "{relocs}");
    for name in ["protected", "hidden", "mixed"] {
        assert!(!relocs.split_whitespace().any(|field| field == name), "{relocs}");
    }
}

#[test]
fn copy_reloc() {
    let mut t = TestDir::new();
    let data = t.obj("data.c", "int answer = 42; int *address = &answer;", &["-fPIC"]);
    let library = link(&t, "libdata.so", &[&data], &["-shared", "-Wl,-soname,libdata.so"]);
    let main = t.obj(
        "main.c",
        "extern int answer, *address; int main(void) { return address != &answer || answer != 42; }",
        &["-fno-pic", "-fno-PIE"],
    );
    let exe = link(&t, "copy", &[&main, &library], &["-no-pie"]);
    let symbols = readelf_stdout(&["--dyn-syms", "-W"], &exe);
    assert_ne!(symbol(&symbols, "answer")[6], "UND");
    let relocs = readelf_stdout(&["-Wr"], &exe);
    assert!(relocs.lines().any(|line| line.contains("R_X86_64_COPY") && line.contains(" answer ")), "{relocs}");
    assert!(run(&t, &exe).is_empty());
}

#[test]
fn canonical_plt() {
    let mut t = TestDir::new();
    let data = t.obj("data.c", "int answer(void) { return 1234; } int (*address)(void) = answer;", &["-fPIC"]);
    let library = link(&t, "libdata.so", &[&data], &["-shared", "-Wl,-soname,libdata.so"]);
    let main = t.obj("main.c", "extern int answer(void); extern int (*address)(void); int main(void) { return address != answer || address() != 1234; }", &["-fno-pic", "-fno-PIE"]);
    let exe = link(&t, "plt", &[&main, &library], &["-no-pie"]);
    let symbols = readelf_stdout(&["--dyn-syms", "-W"], &exe);
    let answer = symbol(&symbols, "answer");
    assert_eq!(answer[6], "UND");
    assert_ne!(u64::from_str_radix(answer[1], 16).unwrap(), 0, "{symbols}");
    assert!(run(&t, &exe).is_empty());
}

#[test]
fn textrel() {
    let mut t = TestDir::new();
    let data = t.obj("data.c", "int answer = 42;", &["-fPIC"]);
    let library = link(&t, "libdata.so", &[&data], &["-shared", "-Wl,-soname,libdata.so"]);
    let readonly =
        t.obj("readonly.s", ".section .rodata\n.quad answer\n.section .note.GNU-stack,\"\",@progbits\n", &[]);
    let linked = link(&t, "libreadonly.so", &[&readonly, &library], &["-shared", "-Wl,-z,notext"]);
    let tags = readelf_stdout(&["-Wd"], &linked);
    assert!(tags.contains("(TEXTREL)"), "{tags}");
    let relocs = readelf_stdout(&["-Wr"], &linked);
    assert!(relocs.lines().any(|line| line.contains("R_X86_64_64") && line.contains(" answer ")), "{relocs}");
}

#[test]
fn weak_extern() {
    let mut t = TestDir::new();
    let object = t.obj(
        "weak.c",
        "extern int absent __attribute__((weak)); int *pointer = &absent; int main(void) { return pointer != 0; }",
        &["-fPIC"],
    );
    let library = link(&t, "libweak.so", &[&object], &["-shared"]);
    let relocs = readelf_stdout(&["-Wr"], &library);
    assert!(relocs.lines().any(|line| line.contains("R_X86_64_64") && line.contains(" absent ")), "{relocs}");
    let exe = link(&t, "weak", &[&object], &["-no-pie", "-Wl,-z,nodynamic-undefined-weak"]);
    let relocs = readelf_stdout(&["-Wr"], &exe);
    assert!(!relocs.split_whitespace().any(|field| field == "absent"), "{relocs}");
    assert!(run(&t, &exe).is_empty());
}

const VERSION_DEFINITIONS: &str = r#"
int v1(void) { return 1; }
int v2(void) { return 2; }
int v3(void) { return 3; }
__asm__(".symver v1,versioned@V1\n.symver v2,versioned@V2\n.symver v3,versioned@@V3");
"#;

const VERSION_CALLS: &str = r#"
int versioned(void), first(void), second(void), third(void);
__asm__(".symver first,versioned@V1\n.symver second,versioned@V2\n.symver third,versioned@V3");
int main(void) {
    return versioned() != 3 || first() != 1 || second() != 2 || third() != 3;
}
"#;

#[test]
fn static_symbol_versions() {
    bald_test_support_host_tools::skip_unless!(glibc_static_available(), "skipping: static glibc unavailable");
    let mut t = TestDir::new();
    let provider = t.obj("versions.c", VERSION_DEFINITIONS, &[]);
    let archive = t.archive("libversions.a", &[&provider], "crs");
    let symbols = readelf_stdout(&["-Ws"], &archive);
    for name in ["versioned@V1", "versioned@V2", "versioned@@V3"] {
        assert_ne!(symbol(&symbols, name)[6], "UND");
    }
    let caller = t.obj("caller.c", VERSION_CALLS, &[]);
    let exe = link(&t, "static-versions", &[&caller, &archive], &["-static"]);
    assert!(run(&t, &exe).is_empty());
}

#[test]
fn dynamic_symbol_versions() {
    let mut t = TestDir::new();
    std::fs::write(t.path("versions.map"), "V1 {}; V2 {} V1; V3 {} V2;").unwrap();
    let provider = t.obj("versions.c", VERSION_DEFINITIONS, &["-fPIC"]);
    let library = link(
        &t,
        "libversions.so",
        &[&provider],
        &["-shared", "-Wl,-soname,libversions.so,--version-script=versions.map"],
    );
    let provided = readelf_stdout(&["--dyn-syms", "-W"], &library);
    for name in ["versioned@V1", "versioned@V2", "versioned@@V3"] {
        assert_ne!(symbol(&provided, name)[6], "UND");
    }
    let caller = t.obj("caller.c", VERSION_CALLS, &[]);
    let exe = link(&t, "dynamic-versions", &[&caller, &library], &[]);
    let required = readelf_stdout(&["--dyn-syms", "-W"], &exe);
    for name in ["versioned@V1", "versioned@V2", "versioned@V3"] {
        assert_eq!(symbol(&required, name)[6], "UND");
    }
    assert!(run(&t, &exe).is_empty());
}

fn common_symbols(strong: bool) {
    let mut t = TestDir::new();
    t.compile("small.s", ".comm shared,64,16\n", &[]);
    t.compile(
        "alternate.s",
        if strong { ".globl shared\n.set shared,0x1234\n" } else { ".data\n.weak shared\nshared: .short 0\n" },
        &[],
    );
    t.compile("large.s", ".comm shared,256,4\n", &[]);
    let object = t.link_ok(&["-r"]);
    let table = readelf_stdout(&["-Ws"], &object);
    let relocatable = symbol(&table, "shared");
    let library = t.link_ok(&["-shared"]);
    let table = readelf_stdout(&["--dyn-syms", "-W"], &library);
    let dynamic = symbol(&table, "shared");
    assert_eq!(relocatable[4], "GLOBAL");
    assert_eq!(dynamic[4], "GLOBAL");
    if strong {
        for entry in [relocatable, dynamic] {
            assert_eq!(entry[6], "ABS");
            assert_eq!(u64::from_str_radix(entry[1], 16).unwrap(), 0x1234);
        }
    } else {
        assert_eq!(relocatable[6], "COM");
        assert_eq!(u64::from_str_radix(relocatable[1], 16).unwrap(), 16);
        assert_eq!(relocatable[2], "256");
        assert_eq!(dynamic[2], "256");
        assert_eq!(u64::from_str_radix(dynamic[1], 16).unwrap() % 16, 0);
        assert!(!["ABS", "COM", "UND"].contains(&dynamic[6]));
    }
}

#[test]
fn common_symbol() {
    common_symbols(false);
}

#[test]
fn override_common_symbol() {
    common_symbols(true);
}

const ARRAY_PRIORITIES: [&str; 5] = ["00000", "65535", "", "60000", "00100"];

fn add_arrays(t: &mut TestDir) -> PathBuf {
    let mut source = String::new();
    for kind in ["init", "fini"] {
        for priority in ARRAY_PRIORITIES {
            let (suffix, name) = if priority.is_empty() {
                (String::new(), format!("{kind}_default"))
            } else {
                (format!(".{priority}"), format!("{kind}_{priority}"))
            };
            source
                .push_str(&format!(".section .{kind}_array{suffix},\"aw\",@{kind}_array\n.p2align 3\n.quad {name}\n"));
        }
    }
    source.push_str(".section .preinit_array,\"aw\",@preinit_array\n.p2align 3\n.quad preinit\n.section .note.GNU-stack,\"\",@progbits\n");
    t.compile("arrays.s", &source, &[])
}

#[test]
fn init_array_order() {
    let mut t = TestDir::new();
    let arrays = add_arrays(&mut t);
    let main = t.obj(
        "main.c",
        r#"
#include <stdio.h>
#define SHOW(name) void name(void) { puts(#name); }
SHOW(init_00000) SHOW(init_00100) SHOW(init_60000) SHOW(init_65535) SHOW(init_default)
SHOW(fini_00000) SHOW(fini_00100) SHOW(fini_60000) SHOW(fini_65535) SHOW(fini_default)
SHOW(preinit)
int main(void) { puts("main"); }
"#,
        &[],
    );
    let exe = link(&t, "arrays", &[&arrays, &main], &[]);
    assert_eq!(
        run(&t, &exe),
        b"preinit\ninit_00000\ninit_00100\ninit_60000\ninit_65535\ninit_default\nmain\nfini_default\nfini_65535\nfini_60000\nfini_00100\nfini_00000\n"
    );
}

#[test]
fn init_array_obj() {
    let mut t = TestDir::new();
    add_arrays(&mut t);
    let object = t.link_ok(&["-r"]);
    let sections = readelf_stdout(&["-WS"], &object);
    let relocs = readelf_stdout(&["-Wr"], &object);
    for (kind, ty) in [("init", "INIT_ARRAY"), ("fini", "FINI_ARRAY"), ("preinit", "PREINIT_ARRAY")] {
        let section = format!(".{kind}_array");
        assert!(sections.lines().any(|line| line.contains(&section) && line.contains(ty)), "{sections}");
        assert!(relocs.contains(&format!(".rela{section}")), "{relocs}");
    }
    for kind in ["init", "fini"] {
        for priority in ["00000", "00100", "60000", "65535", "default"] {
            let target = format!("{kind}_{priority}");
            assert!(relocs.split_whitespace().any(|field| field == target), "{relocs}");
        }
    }
}

#[test]
fn sframe_section_ok() {
    let mut t = TestDir::new();
    let frame = t.obj(
        "frame.s",
        r#"
.section .sframe,"a",@0x6ffffff4
.short 0xdee2
.byte 2,0,3,0,0,0
.long 0,0,0,0,0
.text
.globl answer
.type answer,@function
answer: mov $1234, %eax; ret
.section .note.GNU-stack,"",@progbits
"#,
        &[],
    );
    let main = t.obj("main.c", "int answer(void); int main(void) { return answer() != 1234; }", &[]);
    let exe = link(&t, "sframe", &[&main, &frame], &[]);
    assert!(run(&t, &exe).is_empty());
}

#[test]
fn size_reloc_addend() {
    let mut t = TestDir::new();
    let data = t.obj(
        "size.s",
        r#"
.section .rodata
.globl measured, array
.p2align 3
measured: .quad array@SIZE + 1
array: .zero 24
.size array, . - array
.section .note.GNU-stack,"",@progbits
"#,
        &[],
    );
    let main = t.obj("main.c", "extern const unsigned long measured; int main(void) { return measured != 25; }", &[]);
    let exe = link(&t, "size", &[&main, &data], &[]);
    assert!(run(&t, &exe).is_empty());
}
