//! Whole programs and shared libraries built through the compiler driver:
//! ICF, static links, PLT unwind info, LTO, `--gc-sections` and symbol
//! versions.

use super::*;

/// The size of `.text` in `file`.
fn text_size(f: &Fixture, file: &str) -> u64 {
    f.section(file, ".text").unwrap_or_else(|| panic!("no .text in {file}")).2
}

/// Gold PR 12388: identical code folding seemed to stop folding when the
/// compiler driver also passed `--build-id`. `--build-id` must not change
/// what `--icf=all` folds: the two identical functions share one body (and
/// any symbol left for either names that body).
#[test]
fn pr_12388_icf_folds_with_build_id() {
    let Some(f) = Fixture::native(&["gcc"]) else { return };
    f.cc(
        "gcc",
        "icf.c",
        "int common(void) { return 1; }\n\
         int kept_func(void) { int a = common(); return a * 2 + 7; }\n\
         int folded_func(void) { int a = common(); return a * 2 + 7; }\n\
         int main(void) { return kept_func() + folded_func() == 18 ? 0 : 1; }\n",
        &["-O0", "-ffunction-sections"],
    );
    f.driver_link_ok("gcc", &["-Wl,--build-id=none", "icf.o", "-o", "plain"]);
    f.driver_link_ok("gcc", &["-Wl,--icf=all", "-Wl,--build-id=none", "icf.o", "-o", "folded"]);
    f.driver_link_ok("gcc", &["-Wl,--icf=all", "-Wl,--build-id", "icf.o", "-o", "folded_id"]);
    assert!(f.exec("folded_id").status.success(), "the folded program must still run");
    let (plain, folded, folded_id) = (text_size(&f, "plain"), text_size(&f, "folded"), text_size(&f, "folded_id"));
    assert!(folded < plain, "--icf=all did not fold anything: {folded:#x} vs {plain:#x}");
    assert_eq!(folded_id, folded, "--build-id changed what --icf=all folds");
    let kept = f.symbol("folded_id", "kept_func");
    let other = f.symbol("folded_id", "folded_func");
    assert!(kept.is_some() || other.is_some(), "neither function has a symbol");
    if let (Some(kept), Some(other)) = (kept, other) {
        assert_eq!(kept, other, "the identical functions were not folded");
    }
}

/// Gold PR 12392: a static link on a system that supports IFUNC but uses
/// none left `__rel_iplt_start`/`__rel_iplt_end` (i386) and
/// `__rela_iplt_start`/`__rela_iplt_end` (x86-64) undefined, so libc.a's
/// `__libc_csu_irel` failed to link. Static links must define both bounds,
/// here equal (no IRELATIVE relocations), so the loop over them runs zero
/// times.
#[test]
fn pr_12392_static_links_define_iplt_bounds_without_ifuncs() {
    let Some(f) = Fixture::native(&["as"]) else { return };
    f.asm(
        "ip64",
        ".globl _start\n_start:\n  lea __rela_iplt_start(%rip), %rax\n  lea __rela_iplt_end(%rip), %rdi\n\
         sub %rax, %rdi\n  mov $60, %eax\n  syscall\n.section .note.GNU-stack,\"\",@progbits\n",
    );
    f.gas(
        "as",
        "ip32",
        ".globl _start\n_start:\n  mov $__rel_iplt_end, %ebx\n  sub $__rel_iplt_start, %ebx\n\
         mov $1, %eax\n  int $0x80\n.section .note.GNU-stack,\"\",@progbits\n",
        &["--32"],
    );
    f.gold_ok(&["-static", "-o", "ip64", "ip64.o"]);
    f.gold_ok(&["-m", "elf_i386", "-static", "-o", "ip32", "ip32.o"]);
    for (exe, start, end) in
        [("ip64", "__rela_iplt_start", "__rela_iplt_end"), ("ip32", "__rel_iplt_start", "__rel_iplt_end")]
    {
        let (start, end) = (f.symbol(exe, start), f.symbol(exe, end));
        assert!(start.is_some() && start == end, "{exe}: IPLT bounds {start:x?} {end:x?}");
        let run = if exe == "ip32" { f.exec_i386(exe) } else { f.exec(exe) };
        assert_eq!(run.status.code(), Some(0), "{exe}: the IRELATIVE range must be empty");
    }
}

/// Gold PR 12559: an entry symbol named by `--entry` and defined only in an
/// archive member was not looked up in the archive, so gold warned "cannot
/// find entry symbol" and wrote a program that started at the wrong place.
/// `--entry` must pull the defining member in and start there.
#[test]
fn pr_12559_entry_symbol_pulls_archive_member() {
    let Some(f) = Fixture::native(&["as", "ar"]) else { return };
    let member = f.asm(
        "entry",
        ".text\n.globl entry\n.type entry,@function\nentry:\n  mov $60, %eax\n  mov $7, %edi\n  syscall\n\
         .section .note.GNU-stack,\"\",@progbits\n",
    );
    f.archive("libentry.a", &[&member]);
    let out = f.gold_ok(&["--entry=entry", "libentry.a", "-o", "prog"]);
    assert!(!stderr(&out).contains("entry symbol"), "{}", stderr(&out));
    let entry = f.symbol("prog", "entry").expect("the member defining `entry' was not linked");
    let header = f.readelf(&["-h"], "prog");
    assert!(header.contains(&format!("Entry point address:               {entry:#x}")), "{header}");
    assert_eq!(f.exec("prog").status.code(), Some(7));
}

/// Gold PR 12571: gold wrote no unwind information for the PLT, so
/// debuggers and profilers could not unwind from inside a PLT entry. As GNU
/// ld does (`--ld-generated-unwind-info`, the default), `.eh_frame` must
/// have an FDE covering the `.plt` on x86-64 and i386.
#[test]
fn pr_12571_plt_has_eh_frame_fde() {
    let Some(f) = Fixture::native(&["gcc"]) else { return };
    bald_test_support_host_tools::skip_unless!(bald_test_support_base::i386::toolchain("gcc"));
    let source = "#include <unistd.h>\nint main(void) { return pause() == 12345; }\n";
    f.cc("gcc", "p64.c", source, &["-fcf-protection=none"]);
    f.cc("gcc", "p32.c", source, &["-m32", "-fcf-protection=none"]);
    f.driver_link_ok("gcc", &["-Wl,-z,lazy", "p64.o", "-o", "p64"]);
    f.driver_link_ok("gcc", &["-m32", "-Wl,-z,lazy", "p32.o", "-o", "p32"]);
    for exe in ["p64", "p32"] {
        let (plt, _, size) = f.section(exe, ".plt").unwrap_or_else(|| panic!("{exe}: no .plt"));
        let fdes = fde_ranges(&f, exe);
        assert!(
            fdes.iter().any(|&(start, end)| start <= plt && plt < end)
                && fdes.iter().any(|&(start, end)| start < plt + size && plt + size <= end),
            "{exe}: no FDE covers the .plt [{plt:#x}, {:#x}): {fdes:x?}",
            plt + size
        );
    }
}

/// Gold PR 12629: with `-flto -fuse-linker-plugin`, gold laid out the LTO
/// output objects' `.eh_frame` after crtend's zero terminator, so unwinders
/// walking `.eh_frame` (gdb, profilers) lost the frames of every LTO-built
/// function. Every FDE must come before the terminator and the LTO-built
/// function must be covered by one.
#[test]
fn pr_12629_lto_eh_frame_precedes_terminator() {
    let Some(f) = Fixture::native(&["g++"]) else { return };
    f.write(
        "headers.h",
        "#pragma GCC visibility push(hidden)\nint foo(int const *h);\nlong long bar(float f, float l);\n\
         #pragma GCC visibility pop\nbool go(int j, int const *h);\n",
    );
    f.write(
        "go.cc",
        "#include \"headers.h\"\nbool go(int j, int const *h) {\n  j += foo(&j);\n\
         if (bar(j, (j > 10000) ? 1.f : 100.f) > 10) ++j;\n  j += foo(h);\n  return j > 10;\n}\n",
    );
    f.write(
        "foo.cc",
        "#include \"headers.h\"\n#include <cmath>\n#include <cstdlib>\n\
         int foo(int const *h) { return *h + 1; }\n\
         long long bar(float f, float l) {\n  long long n = 0;\n  while (f > l) {\n    double a = 0;\n\
         do { a = drand48(); a = std::asin(a); } while (a < 1.);\n    a *= 1.e-10;\n\
         f = std::sqrt(f + a); ++n;\n  }\n  return n;\n}\n",
    );
    f.driver_link_ok(
        "g++",
        &["-O2", "-g", "go.cc", "foo.cc", "-flto", "-fuse-linker-plugin", "-fPIC", "-shared", "-o", "libfoo.so"],
    );
    let frames = f.readelf(&["--debug-dump=frames"], "libfoo.so");
    let entries: Vec<&str> =
        frames.lines().filter(|line| line.contains(" FDE ") || line.contains("ZERO terminator")).collect();
    if let Some(zero) = entries.iter().position(|line| line.contains("ZERO terminator")) {
        assert_eq!(zero, entries.len() - 1, "FDEs after the .eh_frame terminator:\n{frames}");
    }
    let go = f.symbol("libfoo.so", "_Z2goiPKi").expect("go(int, int const*)");
    let fdes = fde_ranges(&f, "libfoo.so");
    assert!(fdes.iter().any(|&(start, end)| start <= go && go < end), "no FDE covers go at {go:#x}: {fdes:x?}");
}

/// Gold PR 12818: with `--gc-sections -shared`, the undefined reference to
/// `getcwd` from a collected function stayed in `.dynsym`. An undefined
/// symbol no surviving relocation uses must not be exported.
#[test]
fn pr_12818_gc_sections_drops_dead_undefined_dynsyms() {
    let Some(f) = Fixture::native(&["g++"]) else { return };
    f.cc(
        "g++",
        "test.cpp",
        "#include <string.h>\n#include <stdlib.h>\n#include <unistd.h>\n\
         extern \"C\" int __attribute__((visibility(\"default\"))) func(char *ptr)\n{\n\
         static const char g_const[] = { 1, 1, 0 };\n    memcpy(ptr, g_const, 3);\n    return 0;\n}\n\
         extern \"C\" char *func2(char *ptr)\n{\n    static char buf[4096];\n\
         if (!getcwd(buf, sizeof(buf)))\n        buf[0] = 0;\n#define STR \"test_string\"\n\
         memcpy(ptr, STR, sizeof(STR));\n    return buf;\n}\n",
        &[
            "-O3",
            "-fpic",
            "-fdata-sections",
            "-ffunction-sections",
            "-fvisibility-inlines-hidden",
            "-fvisibility=hidden",
        ],
    );
    f.gold_ok(&["-m", "elf_x86_64", "--gc-sections", "-s", "-shared", "-o", "test.so", "test.o"]);
    let dynsyms = f.readelf(&["--dyn-syms"], "test.so");
    assert!(dynsyms.contains(" func"), "func must stay exported:\n{dynsyms}");
    assert!(!dynsyms.contains("getcwd"), "getcwd is only used by collected code:\n{dynsyms}");
}

/// Gold PR 12879 (a duplicate of 12893): an object defining both `foo` and
/// `foo@VERS1` (from `.symver foo,foo@VERS1`) at the same place got a
/// multiple definition error. GNU ld accepts it and exports `foo@VERS1`.
#[test]
fn pr_12879_symver_same_name_alias_links() {
    let Some(f) = Fixture::native(&["as"]) else { return };
    f.asm("ver", "\t.globl foo\nfoo:\n\t.symver foo,foo@VERS1\n.section .note.GNU-stack,\"\",@progbits\n");
    f.write("ver.v", "VERS1 {\n global:\n   foo;\n};\n");
    f.gold_ok(&["-shared", "-o", "ver.so", "ver.o", "--version-script=ver.v"]);
    let dynsyms = f.readelf(&["--dyn-syms"], "ver.so");
    assert!(dynsyms.contains("foo@VERS1"), "{dynsyms}");
}

/// Gold PR 12893: a symbol versioned both by `.symver a,a@TEST` in the
/// source and by a version script naming `a` gave "multiple definition of
/// 'a'" (the same symbol at the same value). The library must link and
/// export `a@TEST`.
#[test]
fn pr_12893_symver_and_version_script_both_version_a_symbol() {
    let Some(f) = Fixture::native(&["gcc"]) else { return };
    f.cc("gcc", "test-lib.c", "void a() {\n}\n\n__asm__ (\".symver a,a@TEST\");\n", &["-fPIC"]);
    f.write("test.ver", "TEST {\nglobal:\n  a;\nlocal:\n  *;\n};\n");
    f.driver_link_ok("gcc", &["-Wl,--version-script=test.ver", "-shared", "test-lib.o", "-o", "libtest.so"]);
    let dynsyms = f.readelf(&["--dyn-syms"], "libtest.so");
    assert!(dynsyms.contains(" a@TEST"), "{dynsyms}");
}

/// Gold PR 12952 (also part of PR 12525): a shared library defining a
/// versioned symbol and a weak alias of it with a different version
/// (`versioned_symbol@@VER1`, `versioned_alias@@VER2`) made gold fail with
/// an internal error in `override_version`. Both names must be exported
/// with their own versions and, in a program using them, still name one
/// object.
#[test]
fn pr_12952_weak_alias_with_another_version() {
    let Some(f) = Fixture::native(&["gcc"]) else { return };
    f.cc(
        "gcc",
        "alias.c",
        "int versioned_symbol = 1;\n__asm__(\".symver versioned_symbol,versioned_symbol@@VER1\");\n\
         extern int versioned_alias __attribute__ ((weak, alias(\"versioned_symbol\")));\n\
         __asm__(\".symver versioned_alias,versioned_alias@@VER2\");\n",
        &["-fPIC"],
    );
    f.write("alias.map", "VER1 {\n  global:\n    versioned_symbol;\n};\nVER2 {\n  global:\n    versioned_alias;\n};\n");
    f.driver_link_ok("gcc", &["-shared", "alias.o", "-Wl,--version-script,alias.map", "-o", "libalias.so"]);
    let dynsyms = f.readelf(&["--dyn-syms"], "libalias.so");
    assert!(dynsyms.contains("versioned_symbol@@VER1") && dynsyms.contains("versioned_alias@@VER2"), "{dynsyms}");
    f.cc(
        "gcc",
        "main.c",
        "extern int versioned_symbol, versioned_alias;\nint main(void) {\n\
         if (versioned_symbol != 1 || versioned_alias != 1) return 1;\n\
         versioned_symbol = 5;\n  return versioned_alias == 5 ? 0 : 2;\n}\n",
        &[],
    );
    f.driver_link_ok("gcc", &["main.o", "-L.", "-lalias", "-o", "main"]);
    let run = f.exec("main");
    assert_eq!(run.status.code(), Some(0), "{}", stderr(&run));
}

/// Gold PR 13245: with LTO, gold told the plugin a COMDAT function that a
/// shared library also defines was `PREVAILING_DEF` (needed from outside)
/// rather than `PREVAILING_DEF_IRONLY_EXP`, so GCC could not localize it
/// and the new library exported its copy. As with GNU ld and fixed gold,
/// `test()` must not be exported from the LTO-built library.
#[test]
fn pr_13245_lto_comdat_also_in_a_dso_is_not_exported() {
    let Some(f) = Fixture::native(&["g++"]) else { return };
    let inline = "__attribute__ ((noinline))\ninline int test()\n{\n  return 0;\n}\n";
    f.write("t.C", &format!("{inline}\nvoid\ntest3()\n{{\n  test();\n}}\n"));
    f.write(
        "t2.C",
        &format!("{inline}\nextern void test3();\nint test2()\n{{\n  test();\n  test3();\n  return 0;\n}}\n"),
    );
    f.run_ok("g++", &["t.C", "-shared", "-fPIC", "-o", "libt.so"]);
    f.driver_link_ok(
        "g++",
        &["-O2", "t2.C", "-shared", "-fPIC", "-L.", "-lt", "-flto", "-fuse-linker-plugin", "-o", "t2.so"],
    );
    let dynsyms = f.readelf(&["--dyn-syms"], "t2.so");
    let defines =
        |name: &str| dynsyms.lines().any(|line| line.ends_with(&format!(" {name}")) && !line.contains(" UND "));
    assert!(defines("_Z5test2v"), "test2 must be exported:\n{dynsyms}");
    assert!(!defines("_Z4testv"), "the COMDAT test() must not be exported:\n{dynsyms}");
}
