//! A PIC library's hidden IFUNC and its exported alias: whether `dlsym` of
//! the alias, the library's own address-of and its stored pointer agree.
//! Pinned LLD 23 returns unequal pointers for a hidden alias, so each
//! frontend is compared with its corresponding runtime reference.

use bald_test_support_base::elf_core::elf_x86_64_host;
use bald_test_support_base::elf_tools::readelf_stdout;
use bald_test_support_host_tools::asm_links::AsmLinks;
use bald_test_support_host_tools::gnu_ld;
use bald_test_support_host_tools::skip_unless;
use std::path::Path;
use std::process::Command;

const LIBRARY: &str = r#"
static int implementation(void) { return 41; }
static void *pick(void) { return implementation; }
int local(void) __attribute__((ifunc("pick")));
__asm__(".hidden local");
int public(void) __attribute__((alias("local")));
void *address(void) { return local; }
void *stored = local;
int call(void) { return local(); }
"#;

const LOADER: &str = r#"
#include <dlfcn.h>
int main(int argc, char **argv) {
  void *h = dlopen(argv[1], RTLD_NOW);
  if (!h) return 90;
  void *p = dlsym(h, "public");
  void *(*address)(void) = dlsym(h, "address");
  void **stored = dlsym(h, "stored");
  int (*call)(void) = dlsym(h, "call");
  return !p || !address || !stored || !call || p != address()
      || p != *stored || call() != 41;
}
"#;

fn lld(linker: &Path) -> bool {
    linker.file_name().is_some_and(|name| name.to_string_lossy().starts_with("ld.lld"))
}

fn loader_status(t: &AsmLinks) -> Option<i32> {
    Command::new(t.path("loader")).arg(t.path("library.so")).output().unwrap().status.code()
}

#[test]
fn exported_ifunc_alias_addresses_follow_each_reference() {
    skip_unless!(elf_x86_64_host() && gnu_ld().is_file(), "skipping: needs an x86-64 Linux ELF host and GNU ld 2.44");
    let t = AsmLinks::new();
    let library = t.compile("cc", "library.c", &["-fPIC", "-O2"], LIBRARY);
    t.write("loader.c", LOADER);
    t.tool("cc", &["loader.c", "-ldl", "-o", "loader"]);
    for linker in t.gnu_lld_and_bald() {
        for flags in [&[][..], &["-Bsymbolic"], &["-z", "pack-relative-relocs"]] {
            t.link_to_ok(&linker, "library.so", &[&["-shared", &library][..], flags].concat(), false);
            let expected = if lld(&linker) { 1 } else { 0 };
            assert_eq!(loader_status(&t), Some(expected), "{linker:?} {flags:?}");
            let records = readelf_stdout(&["-rW"], &t.path("library.so"));
            assert!(records.contains("R_X86_64_IRELATIVE"), "{linker:?} {flags:?}: {records}");
        }
    }
}

/// Script-assigned IFUNCs have no input symbol at the alias name. Their
/// dynamic symbol must still export the resolver, not the stub. Script
/// aliases follow the same frontend-specific pointer policy as native
/// aliases.
#[test]
fn script_assigned_ifunc_alias_exports_the_resolver() {
    skip_unless!(elf_x86_64_host() && gnu_ld().is_file(), "skipping: needs an x86-64 Linux ELF host and GNU ld 2.44");
    let t = AsmLinks::new();
    t.write("loader.c", LOADER);
    t.tool("cc", &["loader.c", "-ldl", "-o", "loader"]);
    let scripted = t.obj(
        "scripted",
        ".text\nimplementation: mov $41,%eax\nret\n.globl local\n.type local,@gnu_indirect_function\n\
         local: lea implementation(%rip),%rax\nret\n.globl address\naddress: mov public@GOTPCREL(%rip),%rax\nret\n\
         .globl call\ncall: jmp public@PLT\n.data\n.globl stored\nstored: .quad public\n\
         .section .note.GNU-stack,\"\",@progbits\n",
    );
    t.write("alias.ld", "public = local;");
    for linker in t.gnu_lld_and_bald() {
        t.link_to_ok(&linker, "library.so", &["-shared", "-Bsymbolic", &scripted, "-T", "alias.ld"], false);
        let expected = if lld(&linker) { 1 } else { 0 };
        assert_eq!(loader_status(&t), Some(expected), "{linker:?}");
        let symbols = readelf_stdout(&["--dyn-syms", "-W"], &t.path("library.so"));
        let exported = symbols.lines().any(|line| {
            let fields: Vec<&str> = line.split_whitespace().collect();
            fields.len() >= 8
                && fields[3..6] == ["IFUNC", "GLOBAL", "DEFAULT"]
                && fields[6].bytes().all(|byte| byte.is_ascii_digit())
                && (fields[7] == "public" || fields[7].starts_with("public@"))
        });
        assert!(exported, "{linker:?}: {symbols}");
    }
}

/// The names of one IFUNC have one address in a program at a fixed address, and in
/// the libraries that find them there. Bald in GNU mode gave a name that code also
/// calls the stub's address, and another name the resolver's answer. GNU ld and LLD
/// also give two addresses if code computes them without a GOT, so there Bald
/// differs on purpose.
#[test]
fn names_of_one_ifunc_are_equal_in_a_program_at_a_fixed_address() {
    skip_unless!(elf_x86_64_host(), "skipping: needs an x86-64 Linux ELF host");
    let t = AsmLinks::new();
    t.write(
        "names.c",
        "static int implementation(int n) { return n + 1; }\n\
         static void *pick(void) { return implementation; }\n\
         int f(int) __attribute__((ifunc(\"pick\")));\n\
         extern int g(int) __attribute__((alias(\"f\")));\n",
    );
    t.write("library.c", "int f(int), g(int);\nvoid *from_f(void) { return f; }\nvoid *from_g(void) { return g; }\n");
    t.tool("cc", &["-shared", "-fPIC", "library.c", "-o", "library.so"]);
    let tools = format!("-B{}", t.bald("ld").parent().unwrap().display());
    for (calls, result) in [("0", "0"), ("f(1)", "2"), ("g(1)", "2"), ("f(1)+g(1)", "4")] {
        t.write(
            "main.c",
            &format!(
                "int f(int), g(int); void *from_f(void), *from_g(void);\n\
                 int (*volatile a)(int), (*volatile b)(int);\n\
                 int (*volatile stored[])(int) = {{f, g}};\n\
                 int main(void) {{ a = f; b = g;\n\
                   if ({calls} != {result} || a(1) != 2 || b(1) != 2 || stored[0](1) != 2) return 2;\n\
                 #ifdef LIBRARY\n\
                   if ((void *)a != from_f() || (void *)a != from_g()) return 3;\n\
                 #endif\n\
                   return a != b || a != stored[0] || a != stored[1]; }}\n"
            ),
        );
        for code in ["-fPIC", "-fno-pic"] {
            // glibc refuses a library that asks the program for the answer of its resolver, which
            // is what GNU ld and Bald export without a call or a direct address.
            let library = calls != "0" || code == "-fno-pic";
            for kind in [&["-static"][..], &["-no-pie"], &["-no-pie", "-DLIBRARY", "library.so", "-Wl,-rpath,$ORIGIN"]]
            {
                if kind.len() > 1 && !library {
                    continue;
                }
                let words = [&["-O2", code, &tools, "main.c", "names.c", "-o", "program"][..], kind].concat();
                t.tool("cc", &words);
                let status = Command::new(t.path("program")).status().unwrap();
                assert_eq!(status.code(), Some(0), "{calls} {words:?}");
            }
        }
    }
}

/// A library can ask for a name that no file of the program mentions. It gets the address of
/// the names that the program uses. GNU ld and LLD export such a name with its resolver, and
/// then glibc refuses to start the program.
#[test]
fn a_library_finds_an_ifunc_name_that_the_program_does_not_use() {
    skip_unless!(elf_x86_64_host(), "skipping: needs an x86-64 Linux ELF host");
    let t = AsmLinks::new();
    t.write(
        "names.c",
        "static int implementation(int n) { return n + 1; }\n\
         static void *pick(void) { return implementation; }\n\
         int f(int) __attribute__((ifunc(\"pick\")));\n\
         extern int g(int) __attribute__((alias(\"f\")));\n",
    );
    t.write("library.c", "int f(int), g(int);\nvoid *from_f(void) { return f; }\nvoid *from_g(void) { return g; }\n");
    t.tool("cc", &["-shared", "-fPIC", "library.c", "-o", "library.so"]);
    t.write(
        "main.c",
        "int f(int); void *from_f(void), *from_g(void);\n\
         int main(void) { int (*g)(int) = (int (*)(int))from_g();\n\
           return f(1) != 2 || g(1) != 2 ? 2 : from_f() != from_g(); }\n",
    );
    let tools = format!("-B{}", t.bald("ld").parent().unwrap().display());
    for code in ["-fPIC", "-fno-pic"] {
        for script in [None, Some("-Wl,--defsym=h=f")] {
            let mut words = vec![
                "-O2",
                code,
                &tools,
                "-no-pie",
                "main.c",
                "names.c",
                "library.so",
                "-Wl,-rpath,$ORIGIN",
                "-Wl,-E",
                "-o",
                "program",
            ];
            words.extend(script);
            t.tool("cc", &words);
            assert_eq!(Command::new(t.path("program")).status().unwrap().code(), Some(0), "{words:?}");
            let symbols = readelf_stdout(&["--dyn-syms", "-W"], &t.path("program"));
            let row = |name: &str| {
                let row = symbols.lines().map(|line| line.split_whitespace().collect::<Vec<_>>());
                row.filter(|row| row.last() == Some(&name)).map(|row| (row[1].to_owned(), row[3].to_owned())).next()
            };
            assert_eq!(row("f").unwrap().1, "FUNC", "{symbols}");
            assert_eq!(row("f"), row("g"), "{symbols}");
            if script.is_some() {
                assert_eq!(row("f"), row("h"), "{symbols}");
            }
        }
    }
}
