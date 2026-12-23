use super::{GNU, MSVC, assert_exit, link};
use bald_binary_read::endian::{ByteOrder, Le};
use bald_test_support_pe::pe::{
    P, gcc_bald_command, has, header_field, hex, pe_data_directory, read_at_rva, readobj, run, tools,
};
use std::fs;
use std::path::PathBuf;
use std::process::Command;

fn rust_target(target: &str) -> Option<&'static str> {
    let triple = if target == GNU { "x86_64-pc-windows-gnu" } else { MSVC };
    let libdir = run(Command::new("rustc").args(["--target", triple, "--print", "target-libdir"]));
    if !std::path::Path::new(libdir.trim()).is_dir() {
        eprintln!("skipping: {triple}: rustc target libraries unavailable");
        return None;
    }
    Some(triple)
}

fn rust_object(t: &P, triple: &str, name: &str, source: &str) -> PathBuf {
    let src = t.path(&format!("{name}.rs"));
    let obj = src.with_extension("obj");
    fs::write(&src, source).unwrap();
    run(Command::new("rustc")
        .args([
            "--target",
            triple,
            "--edition=2024",
            "--crate-type=lib",
            "--emit=obj",
            "-Copt-level=1",
            "-Cpanic=abort",
        ])
        .arg(&src)
        .arg("-o")
        .arg(&obj));
    obj
}

fn symbol<'a>(dump: &'a str, name: &str) -> &'a str {
    dump.split("  Symbol {")
        .skip(1)
        .find(|entry| entry.lines().any(|line| line.trim().strip_prefix("Name: ") == Some(name)))
        .unwrap_or_else(|| panic!("missing {name}:\n{dump}"))
}

fn assert_symbol(dump: &str, name: &str, value: u32, section: &str, class: &str) {
    let entry = symbol(dump, name);
    assert!(entry.lines().any(|line| line.trim() == format!("Value: {value}")), "{entry}");
    for field in [format!("Section: {section} ("), format!("StorageClass: {class} (")] {
        assert!(entry.contains(&field), "{name}: expected {field:?} in {entry}");
    }
}

#[test]
fn static_lib() {
    if !tools() || !has("llvm-ar") || !has("llvm-lib") {
        eprintln!("skipping: clang, llvm-readobj, llvm-ar and llvm-lib required");
        return;
    }
    for target in [GNU, MSVC] {
        let Some(triple) = rust_target(target) else { continue };
        let t = P::new();
        let c = t.cc_target(target, "obj1.c", "int foo1=1, foo2=2; unsigned fooBar(void) { return foo1 + foo2; }");
        let rust = rust_object(
            &t,
            triple,
            "this_is_a_long_name",
            r##"
#![no_std]

core::arch::global_asm!(r"
    .weak fooWeak
    .set fooWeak, fooWeakBody
    .data
    .p2align 3
    .globl foo_strong, foo_strong_alias, foo_array
foo_strong:
foo_strong_alias:
    .quad 0x1122334411223344
foo_array:
    .short 0xffff, 0xabcd
", options(att_syntax));

#[unsafe(no_mangle)]
pub extern "C" fn fooWeakBody() -> u64 { 0xaabb_ccdd_aabb_ccdd }
"##,
        );
        let members = [c.as_path(), rust.as_path()];
        let archive = if target == GNU { t.llvm_ar("lib.a", &members) } else { t.llvm_lib("lib.lib", &members) };
        let dump = readobj(&["--symbols"], &archive);
        let members: Vec<_> = dump.split("File: ").skip(1).collect();
        assert_eq!(members.len(), 2, "{dump}");
        let member =
            |name| members.iter().copied().find(|member| member.lines().next().unwrap().ends_with(name)).unwrap();
        let c = member("obj1.obj)");
        let rust = member("this_is_a_long_name.obj)");
        let names = |member: &str| {
            let mut names: Vec<_> = member
                .lines()
                .filter_map(|line| line.trim().strip_prefix("Name: "))
                .filter(|name| name.contains("foo"))
                .map(str::to_owned)
                .collect();
            names.sort_unstable();
            names
        };
        assert_eq!(names(c), ["foo1", "foo2", "fooBar"]);
        assert_eq!(names(rust), ["fooWeak", "fooWeakBody", "foo_array", "foo_strong", "foo_strong_alias"]);
        assert_symbol(c, "fooBar", 0, ".text", "External");
        assert_symbol(c, "foo1", 0, ".data", "External");
        assert_symbol(c, "foo2", 4, ".data", "External");
        assert_symbol(rust, "fooWeakBody", 0, ".text", "External");
        assert_symbol(rust, "fooWeak", 0, "IMAGE_SYM_UNDEFINED", "WeakExternal");
        let weak = symbol(rust, "fooWeak");
        assert!(weak.contains("Linked: fooWeakBody (") && weak.contains("Search: Alias (0x3)"), "{weak}");
        assert_symbol(rust, "foo_array", 8, ".data", "External");
        assert_symbol(rust, "foo_strong", 0, ".data", "External");
        assert_symbol(rust, "foo_strong_alias", 0, ".data", "External");

        let consumer = rust_object(
            &t,
            triple,
            "entry",
            r#"
#![no_std]

unsafe extern "C" {
    fn fooBar() -> u32;
    fn fooWeak() -> u64;
    static foo_array: [u16; 2];
    static foo_strong: u64;
    static foo_strong_alias: u64;
}

#[unsafe(no_mangle)]
pub extern "C" fn entry() -> i32 {
    unsafe {
        let sum = u64::from(fooBar()) + fooWeak() + u64::from(foo_array[1]) + foo_strong + foo_strong_alias;
        i32::from(sum != 0xcd00_3365_cd00_df35)
    }
}
"#,
        );
        let image = t.path("static.exe");
        run(link(target, "entry", &image).args([&consumer, &archive]));
        assert_exit(&image, 0);
    }
}

#[test]
fn tls() {
    if !tools() {
        eprintln!("skipping: clang and llvm-readobj required");
        return;
    }
    for target in [GNU, MSVC] {
        let t = P::new();
        let provider = t.cc_flags(
            target,
            "tls.c",
            r"
static __thread volatile unsigned threadlocal_var = 1234;
static __thread volatile unsigned short threadlocal_arr[4] = {0x1111, 0x2222, 0x3333, 0x4444};
void threadlocal_read(unsigned *a, unsigned short *b) {
    *a = threadlocal_var;
    *b = threadlocal_arr[3];
}
void threadlocal_write(unsigned a, unsigned short b) {
    threadlocal_var = a;
    threadlocal_arr[3] = b;
}
",
            &["-fno-emulated-tls"],
        );
        let dump = readobj(&["--symbols", "--relocations"], &provider);
        assert_symbol(&dump, ".tls$", 0, ".tls$", "Static");
        assert_symbol(&dump, "_tls_index", 0, "IMAGE_SYM_UNDEFINED", "External");
        assert_symbol(&dump, "threadlocal_var", 0, ".tls$", "Static");
        assert_symbol(&dump, "threadlocal_arr", 4, ".tls$", "Static");
        for name in ["threadlocal_var", "threadlocal_arr"] {
            assert_eq!(dump.matches(&format!("IMAGE_REL_AMD64_SECREL {name} (")).count(), 2, "{dump}");
        }
        for name in ["threadlocal_read", "threadlocal_write"] {
            let entry = symbol(&dump, name);
            assert!(entry.contains("Section: .text (") && entry.contains("StorageClass: External ("), "{entry}");
        }

        let consumer = t.cc_flags(
            target,
            "entry.c",
            r"
void threadlocal_read(unsigned *, unsigned short *);
void threadlocal_write(unsigned, unsigned short);
static __thread volatile unsigned long long threadlocal_foo = 0xcafecafecafecafeULL;
int entry(void) {
    unsigned a;
    unsigned short b;
    threadlocal_read(&a, &b);
    if (a != 1234 || b != 0x4444) return 1;
    if (threadlocal_foo != 0xcafecafecafecafeULL) return 2;
    threadlocal_write(0xabcdabcd, 0x5555);
    threadlocal_foo = 1;
    threadlocal_read(&a, &b);
    if (a != 0xabcdabcd || b != 0x5555) return 3;
    return threadlocal_foo == 1 ? 0 : 4;
}
",
            &["-fno-emulated-tls"],
        );
        // Minimal PE64 TLS directory for the freestanding consumer. The linker
        // orders .tls, both .tls$ contributions, and the end marker.
        let startup = t.assemble(
            "startup",
            target,
            r#"
.section .tls,"dw"
.p2align 3
tls_begin:
.section .tls$ZZZ,"dw"
tls_end:
    .byte 0
.bss
.p2align 2
.globl _tls_index
_tls_index:
    .long 0
.section .rdata,"dr"
.p2align 3
.globl _tls_used
_tls_used:
    .quad tls_begin, tls_end, _tls_index, 0
    .long 0, 0
"#,
        );
        let image = t.path("tls.exe");
        run(link(target, "entry", &image).args([&startup, &provider, &consumer]));
        let (directory, size) = pe_data_directory(&image, 9);
        assert_eq!(size, 40);
        let tls = read_at_rva(&image, u64::from(directory), size as usize);
        let base = hex(&header_field(&image, "ImageBase"));
        let va = |offset| Le::get_at::<u64>(&tls, offset);
        let (start, end) = (va(0), va(8));
        assert!(base <= start && start < end, "TLS template at {start:#x}..{end:#x}, image base {base:#x}");
        let template = read_at_rva(&image, start - base, (end - start) as usize);
        let provider_values = [0xd2, 0x04, 0, 0, 0x11, 0x11, 0x22, 0x22, 0x33, 0x33, 0x44, 0x44];
        assert!(template.windows(provider_values.len()).any(|bytes| bytes == provider_values), "{template:02x?}");
        let local_value = 0xcafe_cafe_cafe_cafeu64.to_le_bytes();
        assert!(template.windows(local_value.len()).any(|bytes| bytes == local_value), "{template:02x?}");
        assert_exit(&image, 0);
    }
}

#[test]
fn ctor_dtor() {
    const GCC: &str = "x86_64-w64-mingw32-gcc";
    if !tools() || !has(GCC) {
        eprintln!("skipping: clang, llvm-readobj and x64 MinGW GCC required");
        return;
    }
    let Some(triple) = rust_target(GNU) else { return };
    let t = P::new();
    rust_object(
        &t,
        triple,
        "main",
        r#"
#![no_std]

unsafe extern "C" {
    fn __main();
    static foo: u32;
    static mut main_checked_constructor: u32;
}

#[unsafe(no_mangle)]
pub extern "C" fn main() -> i32 {
    unsafe {
        __main();
        if core::ptr::read_volatile(&raw const foo) != 42 { return 1; }
        main_checked_constructor = 1;
    }
    2
}
"#,
    );
    let source = r"
void _Exit(int);
volatile unsigned foo;
unsigned main_checked_constructor;
__attribute__((constructor))
static void init_foo(void) { foo = 42; }
__attribute__((destructor))
static void fini_foo(void) {
    /* A missed constructor must leave main's failure status intact. */
    if (main_checked_constructor) _Exit(42);
}
";
    fs::write(t.path("gcc.c"), source).unwrap();
    run(Command::new(GCC).current_dir(t.dir.path()).args(["-O1", "-c", "gcc.c", "-o", "gcc.obj"]));
    t.cc_flags(GNU, "clang.c", source, &["-ffreestanding"]);
    for object in ["gcc.obj", "clang.obj"] {
        let dump = readobj(&["--relocations"], &t.path(object));
        for section in [".ctors", ".dtors"] {
            assert!(dump.lines().any(|line| line.trim().ends_with(&format!(" {section} {{"))), "{dump}");
        }
        let output = format!("{object}.exe");
        run(&mut gcc_bald_command(GCC, t.dir.path(), &["-Wl,--no-fork", "main.obj", object, "-o", &output]));
        assert_exit(&t.path(&output), 42);
    }
}
