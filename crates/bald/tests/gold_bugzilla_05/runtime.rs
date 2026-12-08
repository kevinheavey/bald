//! Programs that must run correctly: IFUNC GOT entries, TLS, exceptions
//! under incremental linking, ICF and LTO, the large code model and
//! symbol versions.

use super::*;

/// The gold testsuite's `ifuncmain7.c` (local IFUNC called directly and
/// through pointers), with `ifunc_one` inlined.
const IFUNCMAIN7: &str = r#"
#include <stdlib.h>
static void *ifunc_one(int (*f)(void)) { return (void *)f; }
extern int foo(void);
static int one(void) { return -30; }
static void * __attribute__ ((used)) foo_ifunc (void) __asm__ ("foo");
__asm__(".type foo, %gnu_indirect_function");
static void * __attribute__ ((used)) foo_ifunc (void) { return ifunc_one (one); }
typedef int (*foo_p) (void);
foo_p foo_ptr = foo;
foo_p __attribute__ ((noinline)) get_foo_p (void) { return foo_ptr; }
foo_p __attribute__ ((noinline)) get_foo (void) { return foo; }
int main (void) {
  foo_p p = get_foo ();
  if (p != foo) abort ();
  if ((*p) () != -30) abort ();
  p = get_foo_p ();
  if (p != foo) abort ();
  if ((*p) () != -30) abort ();
  if (foo_ptr != foo) abort ();
  if ((*foo_ptr) () != -30) abort ();
  if (foo () != -30) abort ();
  return 0;
}
"#;

/// Gold PR 13249: the RELATIVE relocation for the GOT entry of a local
/// IFUNC symbol in a PIE used the resolver's address as addend instead of
/// the PLT entry's, so `ifuncmain7pie` built at -O0 called the resolver
/// through the pointer. The unoptimised PIE must run correctly.
#[test]
fn pr_13249_local_ifunc_got_entry_in_pie_is_plt_address() {
    let Some(f) = Fixture::native(&["gcc"]) else { return };
    f.cc("gcc", "ifuncmain7.c", IFUNCMAIN7, &["-O0", "-fpie"]);
    f.driver_link_ok("gcc", &["-pie", "ifuncmain7.o", "-o", "ifuncmain7pie"]);
    let run = f.exec("ifuncmain7pie");
    assert!(run.status.success(), "{:?}\n{}", run.status, stderr(&run));
}

/// Gold PR 13359: a TLS general-dynamic access (`-fPIC -O0`) in an
/// executable with no TLS segment of its own, to a variable defined in a
/// shared library (`std::__once_callable` in the report), hit an internal
/// error in `relocate_tls` on x86-64 and i386. It must link and run.
#[test]
fn pr_13359_tls_gd_access_without_own_tls_segment() {
    let Some(f) = Fixture::native(&["gcc"]) else { return };
    let lib = "__thread void *tv;\nvoid *get(void) { return tv; }\n";
    let main = "extern __thread void *tv;\nvoid *get(void);\nstatic int x;\n\
                int main(void) { tv = &x; return (tv == &x && get() == &x) ? 0 : 1; }\n";
    for mode in ["-m64", "-m32"] {
        f.cc("gcc", &format!("lib{mode}.c"), lib, &[mode, "-fPIC", "-O0"]);
        f.cc("gcc", &format!("main{mode}.c"), main, &[mode, "-fPIC", "-O0"]);
        let so = format!("libtv{mode}.so");
        let out = f.driver_link("gcc", &[mode, "-shared", &format!("lib{mode}.o"), "-o", &so]);
        if mode == "-m32" && !out.status.success() {
            eprintln!("skipping -m32: no 32-bit runtime ({})", stderr(&out));
            continue;
        }
        assert!(out.status.success(), "{mode} shared: {}", stderr(&out));
        let exe = format!("main{mode}");
        f.driver_link_ok("gcc", &[mode, &format!("main{mode}.o"), &format!("./{so}"), "-o", &exe]);
        let run = f.exec(&exe);
        assert!(run.status.success(), "{mode}: {:?}\n{}", run.status, stderr(&run));
    }
}

/// Gold PR 13442: with gold's incremental linking the output lost
/// `.eh_frame_hdr`, so a thrown exception was never caught. Bald's own
/// incremental mode (`--incremental`; it rejects gold's `--incremental-full`
/// cleanly) must keep exceptions working in the first link and in an
/// incremental relink after an edit.
#[test]
fn pr_13442_incremental_link_keeps_exception_handling() {
    let Some(f) = Fixture::native(&["g++"]) else { return };
    let main = "#include <exception>\n#include <cstdio>\nint thrower(int);\n\
                int main() {\n  try { thrower(1); } catch (std::exception &e) { std::puts(e.what()); return 0; }\n  return 1;\n}\n";
    f.cc("g++", "demo.cc", main, &[]);
    for version in ["1", "2"] {
        let other = format!(
            "#include <exception>\nint thrower(int i) {{ if (i) throw std::exception(); return {version}; }}\n"
        );
        f.cc("g++", "other.cc", &other, &[]);
        f.driver_link_ok("g++", &["-Wl,--incremental", "demo.o", "other.o", "-o", "demo"]);
        let run = f.exec("demo");
        assert!(run.status.success(), "link {version}: {:?}\n{}", run.status, stderr(&run));
        assert_eq!(stdout(&run), "std::exception\n", "link {version}");
        let phdrs = f.readelf(&["-l"], "demo");
        assert!(phdrs.contains("GNU_EH_FRAME"), "link {version}: no PT_GNU_EH_FRAME\n{phdrs}");
    }
}

/// Gold PR 13521 (a duplicate of PR 18703): a shared library exporting both
/// an unversioned `foo` and the default `foo@@V1` bound references to the
/// unversioned one. The reference must bind to the default version.
#[test]
fn pr_13521_reference_binds_default_version_over_unversioned() {
    let Some(f) = Fixture::native(&["gcc"]) else { return };
    let lib = "int foo_old(void) { return 1; }\nint foo_new(void) { return 2; }\n\
               __asm__(\".symver foo_old,foo@\");\n__asm__(\".symver foo_new,foo@@V1\");\n";
    f.cc("gcc", "lib.c", lib, &["-fPIC"]);
    f.write("v.map", "V1 { global: foo; local: *; };\n");
    f.gold_ok(&["-shared", "-soname", "libt.so", "--version-script", "v.map", "lib.o", "-o", "libt.so"]);
    f.cc("gcc", "main.c", "int foo(void);\nint main(void) { return foo(); }\n", &[]);
    f.driver_link_ok("gcc", &["main.o", "./libt.so", "-o", "main"]);
    let dynsyms = f.readelf(&["--dyn-syms"], "main");
    assert!(dynsyms.lines().any(|line| line.ends_with(" foo@V1 (2)") || line.contains(" foo@V1")), "{dynsyms}");
    assert_eq!(f.exec("main").status.code(), Some(2), "foo must resolve to foo@@V1");
}

/// Gold PR 14262: with `--icf=all` (and LTO), exception handling in a
/// shared library aborted because identical code folding corrupted the
/// unwind information. Exceptions thrown from candidates for folding must
/// still be caught.
#[test]
fn pr_14262_icf_keeps_exceptions_catchable() {
    let Some(f) = Fixture::native(&["g++"]) else { return };
    let lib = "#include <stdexcept>\nint sink;\n\
               void libfoo(int i) { if (i > 0) throw std::runtime_error(\"foo\"); sink += i; }\n\
               void libbar(int i) { if (i > 0) throw std::runtime_error(\"foo\"); sink += i; }\n";
    let main = "#include <stdexcept>\nvoid libfoo(int); void libbar(int);\nint main() {\n  int caught = 0;\n\
                try { libfoo(1); } catch (const std::exception &) { caught++; }\n\
                try { libbar(1); } catch (const std::exception &) { caught++; }\n  return caught == 2 ? 0 : 1;\n}\n";
    f.write("lib.cpp", lib);
    f.write("main.cpp", main);
    let flags = ["-O2", "-flto", "-fPIC", "-ffunction-sections", "-Wl,-E", "-Wl,--icf=all"];
    f.driver_link_ok("g++", &[&flags[..], &["-shared", "lib.cpp", "-o", "liblib.so"]].concat());
    f.driver_link_ok("g++", &[&flags[..], &["main.cpp", "-L.", "-llib", "-o", "main"]].concat());
    let run = f.exec("main");
    assert!(run.status.success(), "{:?}\n{}", run.status, stderr(&run));
}

/// Gold PR 14271: an LTO link with `-static-libgcc -static-libstdc++`
/// broke exception handling (terminate called after throwing). Exceptions
/// must be caught, including ones thrown from a non-LTO object.
#[test]
fn pr_14271_lto_with_static_libgcc_catches_exceptions() {
    let Some(f) = Fixture::native(&["g++"]) else { return };
    let main = "extern int bar(int);\nint main() {\n  try { throw bar(4); } catch (...) {}\n\
                try { bar(-1); } catch (int e) { return e == 7 ? 0 : 2; }\n  return 1;\n}\n";
    f.write("throw_test.cpp", main);
    f.cc("g++", "bar.cpp", "int bar(int i) { if (i < 0) throw 7; return i; }\n", &["-O2"]);
    let args = ["-O2", "-flto", "-fuse-linker-plugin", "-rdynamic", "-static-libgcc", "-static-libstdc++"];
    f.driver_link_ok("g++", &[&args[..], &["throw_test.cpp", "bar.o", "-o", "throw_test"]].concat());
    let run = f.exec("throw_test");
    assert!(run.status.success(), "{:?}\n{}", run.status, stderr(&run));
}

/// Gold PR 14324 (a duplicate of PR 16870): `gcc -mcmodel=large -fPIC`
/// (GOTPC64, GOTOFF64, PLTOFF64 relocations) hit an internal error in
/// `relocate`. The program must link and run.
#[test]
fn pr_14324_large_code_model_pic_links_and_runs() {
    let Some(f) = Fixture::native(&["gcc"]) else { return };
    let src = "int puts(const char *s);\nint main(int argc, char **argv) {\n  puts(\"test\");\n  return 0;\n}\n";
    f.cc("gcc", "test.c", src, &["-mcmodel=large", "-fPIC"]);
    f.driver_link_ok("gcc", &["-mcmodel=large", "-fPIC", "test.o", "-o", "test"]);
    let run = f.exec("test");
    assert!(run.status.success(), "{:?}\n{}", run.status, stderr(&run));
    assert_eq!(stdout(&run), "test\n");
}

/// Gold PR 14342: in an LTO link, a `__thread` variable referenced from
/// the IR and defined in a shared library (`std::__once_callable` in
/// libstdc++) was reported as "used as both __thread and non-__thread".
/// The link must succeed and the TLS accesses work.
#[test]
fn pr_14342_lto_reference_to_shared_tls_symbol() {
    let Some(f) = Fixture::native(&["gcc", "g++"]) else { return };
    f.cc("gcc", "l.c", "__thread int tv = 5;\nint get(void) { return tv; }\n", &["-fPIC"]);
    f.driver_link_ok("gcc", &["-shared", "l.o", "-o", "libl.so"]);
    f.write(
        "m.c",
        "extern __thread int tv;\nint get(void);\nint main(void) { tv = 9; return get() == 9 && tv == 9 ? 0 : 1; }\n",
    );
    f.driver_link_ok("gcc", &["-O2", "-flto", "m.c", "-L.", "-ll", "-o", "m"]);
    let run = f.exec("m");
    assert!(run.status.success(), "{:?}\n{}", run.status, stderr(&run));
    let once = "#include <mutex>\n#include <thread>\nstatic std::once_flag flag;\nstatic int n;\nint main() {\n\
                auto f = [] { std::call_once(flag, [] { ++n; }); };\n  std::thread a(f), b(f);\n\
                a.join(); b.join();\n  return n == 1 ? 0 : 1;\n}\n";
    f.write("thread.cpp", once);
    f.driver_link_ok("g++", &["thread.cpp", "-pthread", "-std=gnu++0x", "-O2", "-flto", "-o", "thread"]);
    let run = f.exec("thread");
    assert!(run.status.success(), "{:?}\n{}", run.status, stderr(&run));
}
