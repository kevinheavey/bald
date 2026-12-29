//! Exports in GNU mode that a loader never sees, and exports that move with the image.
#![cfg(all(target_os = "linux", target_arch = "x86_64", target_env = "gnu"))]

use bald_test_support_base::bald_bfd_executable;
use bald_test_support_base::elf_core::TestDir;
use bald_test_support_base::elf_tools::readelf_stdout;
use bald_test_support_drivers::CheckedCommand;
use std::path::{Path, PathBuf};
use std::process::Command;

/// Sets up the block of its one thread itself, and exits with the variable.
const THREAD: &str = r#"
#include <elf.h>
_Thread_local int first = 1;
BINDING _Thread_local int mine = 5;
static char block[256];
extern const Elf64_Ehdr __ehdr_start;
static long sys(long n, long a, long b) {
    long r;
    __asm__ volatile("syscall" : "=a"(r) : "a"(n), "D"(a), "S"(b) : "rcx", "r11", "memory");
    return r;
}
__attribute__((noinline)) int get(void) { return mine; }
__attribute__((naked, noreturn)) void _start(void) { __asm__("and $-16,%rsp; call go"); }
__attribute__((noreturn, used)) void go(void) {
    const Elf64_Phdr *p = (const void *)((const char *)&__ehdr_start + __ehdr_start.e_phoff);
    char *tp = block + 192;
    for (int i = 0; i < __ehdr_start.e_phnum; i++) {
        if (p[i].p_type != PT_TLS) continue;
        long size = (p[i].p_memsz + p[i].p_align - 1) & -p[i].p_align;
        for (unsigned long j = 0; j < p[i].p_filesz; j++)
            ((volatile char *)tp)[(long)j - size] = ((const char *)p[i].p_vaddr)[j];
    }
    *(char **)tp = tp;
    sys(158, 0x1002, (long)tp);
    sys(60, get(), 0);
    __builtin_unreachable();
}
"#;

fn compile(t: &TestDir, name: &str, source: &str, flags: &[&str]) -> PathBuf {
    let input = t.write(&format!("{name}.c"), source);
    let object = t.path(&format!("{name}.o"));
    Command::new("cc")
        .args(["-O1", "-fPIC", "-fno-stack-protector", "-c"])
        .args(flags)
        .arg(input)
        .arg("-o")
        .arg(&object)
        .checked_as("compile");
    object
}

fn link(t: &TestDir, name: &str, args: &[&str], inputs: &[&Path]) -> PathBuf {
    let output = t.path(name);
    Command::new(bald_bfd_executable())
        .env("BALD_CACHE", "0")
        .arg("-o")
        .arg(&output)
        .args(["--dynamic-linker", "/lib64/ld-linux-x86-64.so.2"])
        .args(args)
        .args(inputs)
        .checked_as("link");
    output
}

/// `--as-needed` drops the only library, so nothing fills in the slot of an
/// exported thread-local variable.
#[test]
fn exported_thread_locals_of_a_static_program_bind_locally() {
    let Some(t) = TestDir::x86_64() else { return };
    let library = link(&t, "unused.so", &["-shared"], &[&compile(&t, "unused", "int unused(void) { return 1; }", &[])]);
    for binding in ["", "__attribute__((weak))"] {
        let object = compile(&t, "thread", THREAD, &[&format!("-DBINDING={binding}")]);
        for export in ["--export-dynamic", "--export-dynamic-symbol=mine", "--no-export-dynamic"] {
            let program = link(&t, "program", &[export, "--as-needed"], &[&object, &library]);
            let status = Command::new(&program).status().unwrap();
            assert_eq!(status.code(), Some(5), "{binding} {export}");
            assert!(!readelf_stdout(&["-lW"], &program).contains("INTERP"));
        }
    }
}

/// A library that `--as-needed` drops defines the variable first, and a later
/// object defines the one that counts. The program only names it weakly.
#[test]
fn thread_locals_that_a_dropped_library_defines_too_bind_locally() {
    let Some(t) = TestDir::x86_64() else { return };
    let library = link(&t, "first.so", &["-shared"], &[&compile(&t, "first", "_Thread_local int mine = 6;", &[])]);
    let user =
        THREAD.replace("BINDING _Thread_local int mine = 5;", "extern __attribute__((weak)) _Thread_local int mine;");
    for model in ["-ftls-model=global-dynamic", "-mtls-dialect=gnu2", "-ftls-model=initial-exec"] {
        let object = compile(&t, "user", &user, &[model]);
        for visibility in ["default", "protected", "hidden"] {
            let source = format!("__attribute__((visibility(\"{visibility}\"))) _Thread_local int mine = 5;");
            let definition = compile(&t, "definition", &source, &[]);
            for args in [["--export-dynamic", "--as-needed"], ["--no-export-dynamic", "--as-needed"]] {
                let program = link(&t, "program", &args, &[&object, &library, &definition]);
                let status = Command::new(&program).status().unwrap();
                assert_eq!(status.code(), Some(5), "{model} {visibility} {args:?}");
            }
        }
    }
}

/// The library of the link has no `late`, but the one that is there when the program runs does. The program exports its
/// weak reference too. With a version of the program's script the loader would look for `late@V1`, which no library has.
#[test]
fn weak_thread_locals_find_a_library_that_defines_them_later() {
    let Some(t) = TestDir::x86_64() else { return };
    let source = r#"
extern __attribute__((weak)) _Thread_local int late;
_Thread_local int mine = 1;
int value(void);
__attribute__((naked, noreturn)) void _start(void) { __asm__("and $-16,%rsp; call go"); }
__attribute__((noreturn, used)) void go(void) {
    int code = value() + mine + late;
    __asm__ volatile("syscall" : : "a"(231L), "D"((long)code));
    __builtin_unreachable();
}
"#;
    let user = compile(&t, "user", source, &["-ftls-model=initial-exec"]);
    let shared = ["-shared", "-soname", "liblate.so"];
    let stub = compile(&t, "stub", "int value(void) { return 0; }", &[]);
    let definition = "int value(void) { return 7; } _Thread_local int late = 42;";
    let definition = compile(&t, "definition", definition, &[]);
    let library_script = format!("--version-script={}", t.write("library.ver", "LIB { global: *; };\n").display());
    for text in ["V1 { global: *; };\n", "V1 { global: late; mine; };\n"] {
        let script = format!("--version-script={}", t.write("program.ver", text).display());
        for kind in ["-pie", "-no-pie"] {
            let library = link(&t, "liblate.so", &shared, &[&stub]);
            let program = link(&t, "program", &[kind, "--export-dynamic", &script], &[&user, &library]);
            link(&t, "liblate.so", &[&shared[..], &[&library_script]].concat(), &[&definition]);
            let status = Command::new(&program).env("LD_LIBRARY_PATH", t.path("")).status().unwrap();
            assert_eq!(status.code(), Some(50), "{kind} {text}");
        }
    }
}

/// GNU ld 2.42 gives `moved` the section index SHN_ABS, so glibc doesn't
/// relocate it, and writes no relocation for a data word that names it. Bald
/// differs on purpose. A number and `ABSOLUTE()` stay absolute.
#[test]
fn an_alias_with_an_offset_moves_with_the_image() {
    let Some(t) = TestDir::x86_64() else { return };
    let table = "long table[2] = {7, 8}; long *inside(void) { return table; }
        extern long moved, still[]; long *word = &moved, *kept = still;";
    // `far` is in no section.
    let aliases = [
        "--defsym",
        "moved=table+8",
        "--defsym",
        "far=table+0x100000",
        "--defsym",
        "still=ABSOLUTE(table)",
        "--defsym",
        "fixed=0x1234",
    ];
    let object = compile(&t, "table", table, &[]);
    let library = link(&t, "libtable.so", &[&["-shared"][..], &aliases].concat(), &[&object]);
    let symbols = readelf_stdout(&["--dyn-syms", "-W"], &library);
    let field = |name: &str, at: usize| {
        let line = symbols.lines().find(|line| line.ends_with(&format!(" {name}"))).unwrap();
        line.split_whitespace().nth(at).unwrap().to_owned()
    };
    assert_eq!(field("fixed", 6), "ABS", "{symbols}");
    assert_eq!(field("still", 6), "ABS", "{symbols}");
    assert_eq!(field("moved", 6), field("table", 6), "{symbols}");
    assert_ne!(field("far", 6), "ABS", "{symbols}");
    let source = t.write(
        "main.c",
        "extern long moved, far, *word, *inside(void); extern char fixed[];\n\
         int main(void) { return !(moved == 8 && &moved == inside() + 1 && word == &moved && (long)fixed == 0x1234 &&\n\
             (long)&far == (long)inside() + 0x100000); }",
    );
    let program = t.path("main");
    Command::new("cc")
        .args(["-fPIC", "-pie"])
        .arg(source)
        .arg(library)
        .arg("-o")
        .arg(&program)
        .checked_as("link the user of the library");
    Command::new(program).checked_as("read the moved alias");

    let source = "extern long moved, *word; long table[2] = {7, 8}; long *word = &moved;
        __attribute__((naked, noreturn)) void _start(void) { __asm__(\"and $-16,%rsp; call go\"); }
        __attribute__((noreturn, used)) void go(void) {
            __asm__ volatile(\"syscall\" : : \"a\"(60), \"D\"(word != table + 1 || word != &moved || *word != 8));
            __builtin_unreachable();
        }";
    let object = compile(&t, "start", source, &[]);
    for relr in ["nopack-relative-relocs", "pack-relative-relocs"] {
        let program = link(&t, "moving", &["-pie", "-z", relr, "--defsym", "moved=table+8"], &[&object]);
        Command::new(program).checked_as("follow a word that names the alias");
    }
}

/// Keep every nomination from a retained library, including an undefined
/// reference. A second library that is dropped cannot supply a missing name.
#[test]
fn executable_exports_follow_the_retained_libraries() {
    let Some(mut t) = TestDir::x86_64() else { return };
    let user = t.object(
        "user.s",
        ".globl _start, pick, extra\n_start: call live@PLT\nmov %eax,%edi\nmov $60,%eax\nsyscall\n\
         pick: mov $21,%eax\nret\nextra: ret\n",
    );
    let other = t.object("unused.s", ".globl extra\nextra: ret\n");
    let dropped = link(&t, "unused.so", &["-shared", "--hash-style=gnu"], &[&other]);
    for (name, tail, extra) in
        [("only", "", false), ("both", ".globl extra\nextra: ret\n", true), ("ref", ".data\n.quad extra\n", true)]
    {
        let mut source =
            format!(".globl live, pick\n.type pick,@function\nlive: jmp pick@PLT\npick: mov $22,%eax\nret\n{tail}\n");
        // Enough other definitions to prefer probing the two proposed exports.
        for i in 0..16 {
            source.push_str(&format!(".globl keep_{i}\nkeep_{i}: ret\n"));
        }
        let provider = t.object(&format!("{name}.s"), &source);
        for hash in ["--hash-style=gnu", "--hash-style=sysv"] {
            let kept = link(&t, "kept.so", &["-shared", hash], &[&provider]);
            for workers in ["--threads=1", "--threads=4"] {
                let program = link(&t, "program", &[workers, "--as-needed"], &[&user, &dropped, &kept]);
                let dynamic = readelf_stdout(&["-dW"], &program);
                assert!(dynamic.contains("kept.so") && !dynamic.contains("unused.so"), "{dynamic}");
                let symbols = readelf_stdout(&["--dyn-syms", "-W"], &program);
                let exported = |symbol| symbols.lines().any(|line| line.split_whitespace().nth(7) == Some(symbol));
                assert!(exported("pick"), "{symbols}");
                assert_eq!(exported("extra"), extra, "{symbols}");
                assert_eq!(Command::new(&program).status().unwrap().code(), Some(21));
            }
        }
    }
}
