//! Links through GCC's LTO plugin (`gcc -flto`, linker as `ld.gold`).

use super::*;

/// Gold PR 11329: `gcc -r -flto -fuse-linker-plugin` on an empty source file
/// made gold segfault in Output_section::name. The relocatable LTO link
/// must not crash and must produce an object.
#[test]
fn pr_11329_relocatable_lto_link_of_empty_file() {
    let Some(f) = Fixture::native(&["gcc"]) else { return };
    f.write("xxx.c", "");
    let out = f.driver_link("gcc", &["-r", "-flto", "-fuse-linker-plugin", "xxx.c", "-o", "out.o"]);
    no_crash(&out, "gcc -r -flto");
    assert!(out.status.success(), "{}", stderr(&out));
    assert!(f.readelf(&["-h"], "out.o").contains("REL (Relocatable file)"));
}

/// Gold PR 11604: with a plugin, a section that --gc-sections reported as
/// removed (`.text.fun2`, only referenced from IR that LTO optimised away)
/// was still laid out in the output. It must really be gone.
#[test]
fn pr_11604_gc_sections_removes_sections_unreferenced_after_lto() {
    let Some(f) = Fixture::native(&["gcc"]) else { return };
    f.cc(
        "gcc",
        "ir.c",
        "int fun2(void);\nstatic int x;\nvoid set_x(int y) { x = y; }\n\
         int fun1(void) { if (x) return fun2(); return 0; }\n",
        &["-O2", "-flto", "-ffunction-sections"],
    );
    f.cc(
        "gcc",
        "main.c",
        "int fun1(void);\nint fun2(void) { return 42; }\nint main(void) { return fun1(); }\n",
        &["-O0", "-ffunction-sections"],
    );
    f.driver_link_ok("gcc", &["-O2", "-flto", "ir.o", "main.o", "-Wl,--gc-sections", "-o", "out"]);
    let syms = f.nm(&[], "out");
    assert!(syms.contains(" fun1"), "{syms}");
    assert!(!syms.contains(" fun2") && !syms.contains("set_x"), "unreferenced functions kept:\n{syms}");
    assert_eq!(f.exec("out").status.code(), Some(0));
}

/// Gold PR 11683: with `-fwhole-program` LTO, `bar` and `vvvvvv` (defined in
/// the IR file, referenced only from a regular object in an archive)
/// were resolved wrongly and the call to `bar` went to address 0. The
/// program must call the real `bar` and read the real `vvvvvv`.
#[test]
fn pr_11683_ir_definitions_referenced_from_archive_member() {
    let Some(f) = Fixture::native(&["gcc", "ar"]) else { return };
    f.cc(
        "gcc",
        "a.c",
        "#include <string.h>\n#include <stdio.h>\nextern int foo(int);\n\
         void bar(void) { printf(\"bar\\n\"); }\nextern int src[], dst[];\nint vvvvvv;\n\
         int main(void)\n{\n  int ret;\n  vvvvvv = 12;\n  ret = foo(20);\n  \
         memcpy(dst, src, 100);\n  return ret + 3;\n}\n",
        &["-flto", "-O2"],
    );
    let b = f.cc(
        "gcc",
        "b.c",
        "#include <stdio.h>\nint src[100];\nint dst[100];\nextern int vvvvvv;\nextern void bar(void);\n\
         int foo(int c)\n{\n  printf(\"Hello world: %d\\n\", c);\n  bar();\n  return 1000 + vvvvvv;\n}\n",
        &["-O2"],
    );
    f.archive("libb.a", &[&b]);
    f.driver_link_ok("gcc", &["-flto", "a.o", "-L.", "-lb", "-O2", "-fwhole-program", "-o", "f"]);
    let out = f.exec("f");
    assert_eq!(stdout(&out), "Hello world: 20\nbar\n");
    assert_eq!(out.status.code(), Some((1000 + 12 + 3) & 0xff));
}

/// Gold PR 12305: LTO code generation introduced calls to libgcc helpers
/// (`__udivdi3` on i386) that no IR symbol table mentioned, and gold had
/// already finished with libgcc.a: "undefined reference to '__udivdi3'".
/// Archives must be searched again for the LTO output's new references.
#[test]
fn pr_12305_lto_generated_libgcc_calls_are_resolved() {
    let Some(f) = Fixture::native(&["gcc"]) else { return };
    // x86-64: 128-bit division becomes a call to __udivti3.
    f.cc(
        "gcc",
        "t.c",
        "#include <stdio.h>\n#include <stdlib.h>\n\
         __attribute__((noinline)) unsigned __int128 divide(unsigned __int128 a, unsigned long long b) \
         { return a / b; }\n\
         int main(int argc, char **argv)\n{\n  (void)argv;\n  \
         unsigned __int128 a = ((unsigned __int128)strtoull(\"123456789\", 0, 10) << 64) | 77;\n  \
         unsigned long long b = strtoull(\"1000003\", 0, 10) + argc - 1;\n  \
         unsigned __int128 q = divide(a, b);\n  \
         printf(\"%llu %llu\\n\", (unsigned long long)(q >> 64), (unsigned long long)q);\n  return 0;\n}\n",
        &["-O2", "-flto"],
    );
    f.driver_link_ok("gcc", &["-O2", "-flto", "t.o", "-o", "t"]);
    assert_eq!(stdout(&f.exec("t")), "123 8419437671809498120\n");
    bald_test_support_host_tools::skip_unless!(f.have_m32());
    // i386, as reported: 64-bit division becomes a call to __udivdi3.
    f.cc(
        "gcc",
        "t32.c",
        "#include <stdio.h>\n#include <stdlib.h>\n\
         __attribute__((noinline)) unsigned long long divide(unsigned long long tval, long hz) \
         { return tval / hz; }\n\
         int main(int argc, char **argv)\n{\n  (void)argv;\n  \
         unsigned long long a = strtoull(\"123456789012345\", 0, 10);\n  long hz = 100 + argc - 1;\n  \
         printf(\"%llu\\n\", divide(a, hz));\n  return 0;\n}\n",
        &["-m32", "-O2", "-flto"],
    );
    f.driver_link_ok("gcc", &["-m32", "-O2", "-flto", "t32.o", "-o", "t32"]);
    assert_eq!(stdout(&f.exec("t32")), "1234567890123\n");
}
