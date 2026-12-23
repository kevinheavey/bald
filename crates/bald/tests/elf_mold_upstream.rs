//! Linux ELF additions between mold v3.0.0 and 331ac6636.
//! The Rust tests use independent fixtures for the upstream assertions.

#![cfg(all(target_os = "linux", target_arch = "x86_64", target_env = "gnu"))]

use bald_test_support_base::elf_core::TestDir;
use bald_test_support_base::elf_tools::readelf_stdout;
use bald_test_support_drivers::CheckedCommand;
use bald_test_support_dynamic::driver::{compile_with, with_bald};
use bald_test_support_host_tools::elf_image::Image;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};

fn link(t: &TestDir, name: &str, inputs: &[&Path], options: &[&str]) -> (PathBuf, Output) {
    let image = t.path(name);
    let output = with_bald("cc", t)
        .current_dir(t.dir.path())
        .args(inputs)
        .args(options)
        .output_file(&image)
        .checked_as("link mold fixture");
    (image, output)
}

fn run(image: &Path) -> Vec<u8> {
    Command::new(image).checked_as("run mold fixture").stdout
}

#[test]
fn icf_addrsig_mixed() {
    let Some(t) = TestDir::with_tools(&["clang"]) else { return };
    let addrsig = compile_with(
        &t,
        "clang",
        &["-fdata-sections", "-faddrsig"],
        "constant.c",
        "const int first[] = {7,8,9}, second[] = {7,8,9};",
    );
    assert!(readelf_stdout(&["-WS"], &addrsig).contains(".llvm_addrsig"));
    let caller = compile_with(
        &t,
        "clang",
        &["-fno-addrsig"],
        "main.c",
        r#"
extern const int first[], second[];
int main(void) {
    const int *volatile a = first, *volatile b = second;
    return a == b || *a != 7 || *b != 7;
}
"#,
    );
    for mode in ["-Wl,--icf=safe", "-Wl,--icf=all"] {
        let (exe, _) = link(&t, "mixed", &[&addrsig, &caller], &[mode]);
        assert!(run(&exe).is_empty());
    }
}

#[test]
fn icf_defsym() {
    let mut t = TestDir::new();
    let funcs = t.obj(
        "functions.c",
        r#"
extern char left, right;
void *first(void) { return &left; }
void *second(void) { return &right; }
"#,
        &["-fPIC", "-ffunction-sections", "-O2"],
    );
    let caller = t.object(
        "main.c",
        r#"
#include <stdint.h>
void *first(void), *second(void);
int main(void) { return (uintptr_t)first() != 0x1100 || (uintptr_t)second() != 0x2300; }
"#,
    );
    let (exe, _) = link(
        &t,
        "defsym",
        &[&funcs, &caller],
        &["-no-pie", "-Wl,--icf=all,--defsym=left=0x1100,--defsym=right=0x2300"],
    );
    assert!(run(&exe).is_empty());
}

#[test]
fn icf_safe_address_taken() {
    let Some(t) = TestDir::with_tools(&["clang"]) else { return };
    let functions = compile_with(
        &t,
        "clang",
        &["-fPIC", "-O2", "-ffunction-sections", "-faddrsig"],
        "functions.c",
        r#"
int first(int x) { return x * 7 + 3; }
int second(int x) { return x * 7 + 3; }
int direct(int x) { return x * 7 + 3; }
int direct_clone(int x) { return x * 7 + 3; }
"#,
    );
    let getters = compile_with(
        &t,
        "clang",
        &["-fPIC", "-O2", "-ffunction-sections", "-faddrsig"],
        "getters.c",
        r#"
int first(int), second(int);
int (*get_first(void))(int) { return first; }
int (*get_second(void))(int) { return second; }
"#,
    );
    let main = compile_with(
        &t,
        "clang",
        &["-fPIC", "-O2", "-faddrsig"],
        "main.c",
        r#"
int first(int), second(int), direct(int), direct_clone(int);
int (*get_first(void))(int);
int (*get_second(void))(int);
int main(void) {
    return get_first() == get_second() || get_second() != second || direct(1) != 10 || direct_clone(2) != 17;
}
"#,
    );
    let (exe, _) = link(&t, "safe", &[&functions, &getters, &main], &["-Wl,--icf=safe"]);
    assert!(run(&exe).is_empty());
    let image = Image::read(&exe);
    assert_ne!(image.symbol("first"), image.symbol("second"));
    assert_ne!(image.symbol("get_first"), image.symbol("get_second"));
    // Bald follows LLD's safe policy, excluding address-significant sections
    // from both sides of the fold. Two call-only functions can still fold.
    assert_eq!(image.symbol("direct"), image.symbol("direct_clone"));
}

#[test]
fn icf_string_literal() {
    let mut t = TestDir::new();
    let a = t.object(
        "a.s",
        r#"
.section .rodata.str1.1,"aMS",@progbits,1
.asciz "padding before the string"
.Lstr: .asciz "test!"
.section .text.first,"ax",@progbits
.globl first
first: lea .Lstr(%rip), %rax; ret
.section .note.GNU-stack,"",@progbits
"#,
    );
    let b = t.object(
        "b.s",
        r#"
.section .rodata.str1.1,"aMS",@progbits,1
.Lstr: .asciz "test!"
.section .text.second,"ax",@progbits
.globl second
second: lea .Lstr(%rip), %rax; ret
.section .note.GNU-stack,"",@progbits
"#,
    );
    let main = t.object(
        "main.c",
        r#"
#include <string.h>
const char *first(void), *second(void);
int main(void) { return strcmp(first(), "test!") || strcmp(second(), "test!"); }
"#,
    );
    let (exe, _) = link(&t, "strings", &[&a, &b, &main], &["-Wl,--icf=all"]);
    assert!(run(&exe).is_empty());
    let image = Image::read(&exe);
    assert_eq!(image.symbol("first"), image.symbol("second"));
}

#[test]
fn icf_fde_padding() {
    let mut t = TestDir::new();
    let funcs = t.object(
        "frames.s",
        r#"
.section .text.first,"ax",@progbits
.globl first
first: mov $5, %eax; ret
.section .text.second,"ax",@progbits
.globl second
second: mov $5, %eax; ret
.section .eh_frame,"a",@progbits
.Lcie:
.long 16, 0
.byte 1
.asciz "zR"
.byte 1, 0x78, 16, 1, 0x1b, 0, 0, 0
.long 16, . - .Lcie, first - ., 6, 0
.long 20, . - .Lcie, second - ., 6, 0, 0
.section .note.GNU-stack,"",@progbits
"#,
    );
    let main =
        t.object("main.c", "int first(void), second(void); int main(void) { return first() != 5 || second() != 5; }");
    let (exe, _) = link(&t, "frames", &[&funcs, &main], &["-Wl,--icf=all"]);
    assert!(run(&exe).is_empty());
    let image = Image::read(&exe);
    assert_eq!(image.symbol("first"), image.symbol("second"));
}

#[test]
fn ifunc_preemptible() {
    let mut t = TestDir::new();
    let dso = t.obj(
        "ifunc.c",
        r#"
typedef int Func(void);
static int dso_impl(void) { return 101; }
static Func *resolve(void) { return dso_impl; }
int chosen(void) __attribute__((ifunc("resolve")));
int from_call(void) { return chosen(); }
Func *from_address(void) { return chosen; }
Func *from_data = chosen;
"#,
        &["-fPIC"],
    );
    let (library, _) = link(&t, "libchoice.so", &[&dso], &["-shared", "-Wl,-soname,libchoice.so"]);
    let main = t.object(
        "main.c",
        r#"
typedef int Func(void);
int chosen(void) { return 42; }
int from_call(void);
Func *from_address(void);
extern Func *from_data;
int main(void) { return from_call() != 42 || from_address() != chosen || from_data != chosen; }
"#,
    );
    let (exe, _) = link(&t, "preempt", &[&main, &library], &["-Wl,-rpath,$ORIGIN"]);
    assert!(run(&exe).is_empty());
}

#[test]
fn ifunc_indirect_entry_has_endbr64_with_ibt() {
    let mut t = TestDir::new();
    let main = t.obj(
        "main.c",
        r#"
static int impl(void) { return 3; }
static int (*resolve(void))(void) { return impl; }
int selected(void) __attribute__((ifunc("resolve")));
int (*volatile pointer)(void) = selected;
int main(void) { return selected() != 3 || pointer() != 3; }
"#,
        &["-fno-PIE", "-fcf-protection=branch"],
    );
    let (exe, _) = link(&t, "ibt", &[&main], &["-no-pie", "-Wl,-z,ibtplt"]);
    assert!(run(&exe).is_empty());
    let image = Image::read(&exe);
    let address = u64::from_le_bytes(image.bytes_at(image.symbol("pointer"), 8).try_into().unwrap());
    assert_eq!(image.bytes_at(address, 4), [0xf3, 0x0f, 0x1e, 0xfa]);
}

fn bsd_archive(short_index_name: bool) {
    let mut t = TestDir::new();
    let member = t.object("member.c", "int archive_member(void) { return 43; }");
    let caller = t.object("main.c", "int archive_member(void); int main(void) { return archive_member() != 43; }");
    let object = std::fs::read(member).unwrap();
    let mut bytes = b"!<arch>\n".to_vec();
    // BSD short member names are space padded and have no trailing slash.
    // BSD ar normally stores the index name in an extended member header.
    let (index_name, index): (&str, &[u8]) =
        if short_index_name { ("__.SYMDEF_64", b"empty index") } else { ("#1/16", b"__.SYMDEF_64\0\0\0\0empty index") };
    for (name, data) in [(index_name, index), ("member.o", &object)] {
        let header = format!("{name:16}{:<12}{:<6}{:<6}{:<8}{:<10}`\n", 0, 0, 0, "644", data.len());
        bytes.extend(header.bytes());
        bytes.extend(data);
        if data.len() % 2 != 0 {
            bytes.push(b'\n');
        }
    }
    let archive = t.write("libbsd.a", bytes);
    if short_index_name {
        // GNU ld 2.44 finds no index under a short name, as Bald's GNU mode;
        // mold and ld.lld 23 link the member, ld.lld warning about the index.
        let refused = with_bald("cc", &t).current_dir(t.dir.path()).arg(&caller).arg(&archive).output().unwrap();
        assert!(String::from_utf8_lossy(&refused.stderr).contains("archive has no index; run ranlib to add one"));
        let (exe, _) = link(&t, "bsd", &[&caller, &archive], &["-fuse-ld=lld"]);
        assert!(run(&exe).is_empty());
        return;
    }
    let (exe, trace) = link(&t, "bsd", &[&caller, &archive], &["-Wl,-t,-t"]);
    let trace = String::from_utf8_lossy(&trace.stdout);
    assert!(trace.lines().any(|line| line.ends_with("libbsd.a)member.o")), "{trace}");
    assert!(run(&exe).is_empty());
}

#[test]
fn archive_bsd() {
    bsd_archive(false);
}

#[test]
fn archive_bsd_short_index_name() {
    bsd_archive(true);
}

#[test]
fn no_error_rwx_segments() {
    let mut t = TestDir::new();
    let main = t.object("main.c", "int main(void) { return 0; }");
    let (exe, _) =
        link(&t, "rwx", &[&main], &["-Wl,--no-warn-rwx-segments,--no-error-rwx-segments,--no-error-execstack"]);
    assert!(run(&exe).is_empty());
}

#[test]
fn no_mmap_output_file() {
    let mut t = TestDir::new();
    let main = t.object("main.c", "int main(void) { return 0; }");
    let (normal, _) = link(&t, "normal", &[&main], &[]);
    let (buffered, _) = link(&t, "buffered", &[&main], &["-Wl,--no-mmap-output-file"]);
    assert!(std::fs::read(normal).unwrap() == std::fs::read(&buffered).unwrap());
    assert!(run(&buffered).is_empty());
}

#[test]
fn relocatable_many_sections() {
    let mut t = TestDir::new();
    let mut input = String::new();
    for n in 0..65_400 {
        input.push_str(&format!(".section .data.probe{n},\"aw\",@progbits\n.byte 1\n"));
    }
    t.add_source("sections.s", &input);
    t.add_source("main.c", "int main(void) { return 0; }");
    let combined = t.link_ok(&["-r"]);
    let header = std::fs::read(&combined).unwrap();
    let shoff = u64::from_le_bytes(header[40..48].try_into().unwrap()) as usize;
    assert_eq!(&header[60..62], &[0, 0]);
    assert!(u64::from_le_bytes(header[shoff + 32..shoff + 40].try_into().unwrap()) >= 65_400);
    let (exe, _) = link(&t, "many-sections", &[&combined], &[]);
    assert!(run(&exe).is_empty());
}

#[test]
fn symver_preemptible() {
    let mut t = TestDir::new();
    let defs = t.obj(
        "versioned.c",
        r#"
int value = 5;
int selected(void) { return 7; }
__asm__(".symver value,value@V1\n.symver selected,selected@V1");
int get_value(void) { return value; }
int call_selected(void) { return selected(); }
"#,
        &["-fPIC"],
    );
    let references = r#"
extern int old_value;
int old_selected(void);
__asm__(".symver old_value,value@V1\n.symver old_selected,selected@V1");
int get_version(void) { return old_value; }
int call_version(void) { return old_selected(); }
"#;
    let refs = t.obj("refs.c", references, &["-fPIC"]);
    let main = t.obj(
        "main.c",
        r#"
extern int value;
__asm__(".symver value,value@V1");
int selected(void) { return 2; }
int get_value(void), call_selected(void), get_version(void), call_version(void);
int main(void) {
    value = 42;
    return get_value() != 42 || get_version() != 42 || call_selected() != 2 || call_version() != 2;
}
"#,
        &["-fno-PIC", "-fno-PIE"],
    );
    t.write("versions.map", "V1 {}; V2 { global: get_*; call_*; local: *; };");
    let check = |objects: &[&Path], flags: &[&str]| {
        let mut so_options = vec!["-shared", "-Wl,--version-script=versions.map,-soname,libversioned.so"];
        so_options.extend(flags);
        let (library, _) = link(&t, "libversioned.so", objects, &so_options);
        let (exe, _) = link(&t, "symver", &[&main, &library], &["-no-pie", "-Wl,-E,-rpath,$ORIGIN"]);
        assert!(run(&exe).is_empty());
    };
    check(&[&defs, &refs], &[]);

    let (partial, _) = link(&t, "partial.o", &[&defs, &refs], &["-nostdlib", "-r"]);
    check(&[&partial], &[]);

    let plugin = Command::new("gcc").arg("-print-file-name=liblto_plugin.so").output();
    if plugin.is_ok_and(|o| o.status.success() && Path::new(String::from_utf8_lossy(&o.stdout).trim()).is_file()) {
        let ir = compile_with(&t, "gcc", &["-fPIC", "-flto"], "ir.c", references);
        check(&[&defs, &ir], &["-flto"]);
    } else {
        eprintln!("skipping: LTO variant: GCC's liblto_plugin.so is unavailable");
    }
}

#[test]
fn z_global() {
    let mut t = TestDir::new();
    let object = t.obj("function.c", "int answer(void) { return 42; }", &["-fPIC"]);
    let (library, _) = link(&t, "libglobal.so", &[&object], &["-shared", "-Wl,-z,global"]);
    let dynamic = readelf_stdout(&["-Wd"], &library);
    assert!(dynamic.lines().any(|line| line.contains("(FLAGS_1)") && line.contains("GLOBAL")), "{dynamic}");
}

/// mold makes `.openbsd.randomdata` a RELRO `PT_OPENBSD_RANDOMIZE` segment
/// on every target. ld.lld 23, which Bald follows here, does so only for
/// OpenBSD: on Linux the section is ordinary writable data in both modes.
#[test]
fn openbsd_randomdata() {
    let mut t = TestDir::new();
    let main = t.object(
        "main.c",
        r#"
#include <errno.h>
#include <stdio.h>
#include <unistd.h>
static long sample __attribute__((section(".openbsd.randomdata")));
int main(void) {
    int fd[2];
    if (pipe(fd) || write(fd[1], "x", 1) != 1) return 1;
    ssize_t bytes = read(fd[0], &sample, 1);
    if (bytes == 1) puts("writable");
    else if (bytes == -1 && errno == EFAULT) puts("read-only");
    else return 2;
    return 0;
}
"#,
    );
    let (protected, _) = link(&t, "protected", &[&main], &["-Wl,-z,relro"]);
    let segments = readelf_stdout(&["-Wl"], &protected);
    assert!(!segments.contains("OPENBSD_RANDOM") && !segments.contains("LOOS+0x5a3dbe6"), "{segments}");
    assert_eq!(run(&protected), b"writable\n");
    let (writable, _) = link(&t, "writable", &[&main], &["-Wl,-z,norelro"]);
    assert_eq!(run(&writable), b"writable\n");
}
