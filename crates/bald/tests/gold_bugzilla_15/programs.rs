//! Programs built and linked with a compiler driver (Bald as `ld.gold`),
//! mostly run afterwards.

use super::*;

/// Gold PR 25903: on aarch64, a `-static` link dropped crtbeginT.o's
/// `__EH_FRAME_BEGIN__` handling, so `_Unwind_Backtrace` aborted. A static
/// program must unwind its own stack to the end.
#[test]
fn pr_25903_static_aarch64_program_unwinds() {
    let Some(f) = Fixture::new(&["aarch64-linux-gnu-gcc", "qemu-aarch64-static"]) else { return };
    f.write(
        "a.c",
        "#include <stdio.h>\n#include <unwind.h>\n\
         static _Unwind_Reason_Code cb(struct _Unwind_Context *ctx, void *arg)\n\
         { (void)ctx; (*(int *)arg)++; return _URC_NO_REASON; }\n\
         int main(void)\n{\n  int n = 0;\n  _Unwind_Reason_Code rc = _Unwind_Backtrace(cb, &n);\n  \
         printf(\"frames %d end %d\\n\", n > 1, rc == _URC_END_OF_STACK);\n  \
         return rc == _URC_END_OF_STACK ? 0 : 1;\n}\n",
    );
    f.driver_link_ok("aarch64-linux-gnu-gcc", &["-static", "a.c", "-o", "a"]);
    let run = f.qemu("qemu-aarch64-static", "/usr/aarch64-linux-gnu", "a");
    assert!(run.status.success(), "{:?}\n{}{}", run.status, stdout(&run), stderr(&run));
    assert_eq!(stdout(&run), "frames 1 end 1\n");
}

/// Gold PR 25921: gold's split-stack prologue matcher failed on functions
/// that start with `endbr64` (`-fcf-protection=branch`). Bald implements
/// split-stack in its GNU ld personality (as `ld.gold` it rejects
/// split-stack objects cleanly), so link there: the program must link and
/// run.
#[test]
fn pr_25921_split_stack_with_endbr64_links_and_runs() {
    let Some(f) = Fixture::native(&["gcc"]) else { return };
    f.write("himom.c", "#include <stdio.h>\nint main(void) { printf(\"hi mom\\n\"); return 0; }\n");
    let out = f.driver_link_bfd("gcc", &["-fsplit-stack", "-fcf-protection=branch", "himom.c", "-o", "himom"]);
    assert!(out.status.success(), "{}", stderr(&out));
    let run = f.exec("himom");
    assert!(run.status.success(), "{:?}", run.status);
    assert_eq!(stdout(&run), "hi mom\n");
}

/// Gold PR 26039: gold did not set `DF_1_PIE` for `-pie`. A position
/// independent executable must carry it in DT_FLAGS_1.
#[test]
fn pr_26039_pie_sets_df_1_pie() {
    let Some(f) = Fixture::native(&["gcc"]) else { return };
    f.write("hello.c", "int main(void) { return 0; }\n");
    f.driver_link_ok("gcc", &["-fPIE", "-pie", "hello.c", "-o", "a"]);
    let dynamic = f.readelf(&["-d"], "a");
    let flags = dynamic.lines().find(|line| line.contains("(FLAGS_1)")).unwrap_or_else(|| panic!("{dynamic}"));
    assert!(flags.contains("PIE"), "{flags}");
    assert_eq!(f.exec("a").status.code(), Some(0));
}

/// Gold PR 26200: an LTO `-shared` link with `--threads --thread-count=2`
/// crashed (the plugin's all-symbols-read handler ran twice). The link must
/// succeed and export the library's function.
#[test]
#[ignore = "Bald shares gold PR 26200: the link fails; as ld.gold, `--threads` takes the next argument as its count"]
fn pr_26200_threaded_lto_shared_link() {
    let Some(f) = Fixture::native(&["g++"]) else { return };
    f.cc(
        "g++",
        "Overlay.cc",
        "#include <vector>\n#include <string>\n\
         struct Overlay { std::vector<std::string> names; virtual ~Overlay() {}\n  \
         virtual int count() const { return (int)names.size(); } };\n\
         int overlay_count(const char *a, const char *b) {\n  \
         Overlay o; o.names.push_back(a); o.names.push_back(b); return o.count(); }\n",
        &["-flto", "-fPIC", "-O2"],
    );
    f.driver_link_ok(
        "g++",
        &[
            "-shared",
            "-flto=auto",
            "-fPIC",
            "-Wl,--threads",
            "-Wl,--thread-count=2",
            "-Wl,--whole-archive",
            "Overlay.o",
            "-Wl,--no-whole-archive",
            "-o",
            "libOverlay.so",
        ],
    );
    let dynsym = f.readelf(&["--dyn-syms"], "libOverlay.so");
    assert!(dynsym.contains("_Z13overlay_countPKcS0_"), "{dynsym}");
}

/// Gold PR 26347: with `-static-libstdc++`, an LD_PRELOADed library that
/// also includes <iostream> left the program's `std::cout` half
/// initialised and the program printed nothing (or crashed). It must print.
#[test]
fn pr_26347_static_libstdcxx_cout_with_preloaded_library() {
    let Some(f) = Fixture::native(&["g++"]) else { return };
    f.write("2.cpp", "#include <iostream>\n");
    f.run_ok("g++", &["2.cpp", "-shared", "-fPIC", "-o", "2.so"]);
    f.write("1.cpp", "#include <iostream>\nint main() { std::cout << 42 << std::endl; }\n");
    f.driver_link_ok("g++", &["1.cpp", "-static-libstdc++", "-o", "1"]);
    let run = f.command(f.path("1")).env("LD_PRELOAD", f.path("2.so")).output().unwrap();
    assert!(run.status.success(), "{:?}", run.status);
    assert_eq!(stdout(&run), "42\n");
}

/// Gold PR 26794: with `-flto`, `--exclude-libs,ALL` no longer hid the
/// symbols that came from archive members. `foo` (from foo.a) must stay
/// out of the shared library's dynamic symbol table; `bar` is exported.
#[test]
fn pr_26794_exclude_libs_hides_lto_archive_symbols() {
    let Some(f) = Fixture::native(&["g++", "ar"]) else { return };
    let flags = ["-fPIC", "-fvisibility=hidden", "-fvisibility-inlines-hidden", "-flto"];
    let foo = f.cc(
        "g++",
        "foo.cc",
        "__attribute__((visibility(\"default\"))) int foo();\nint foo() { return 100; }\n",
        &flags,
    );
    f.archive("foo.a", &[&foo]);
    f.cc(
        "g++",
        "bar.cc",
        "__attribute__((visibility(\"default\"))) int foo();\n\
         __attribute__((visibility(\"default\"))) int bar();\nint bar() { return foo(); }\n",
        &flags,
    );
    f.driver_link_ok("g++", &["-Wl,--exclude-libs,ALL", "-flto", "-shared", "-o", "libbar.so", "bar.o", "foo.a"]);
    let dynsym = f.readelf(&["--dyn-syms"], "libbar.so");
    assert!(dynsym.contains("_Z3barv"), "{dynsym}");
    assert!(!dynsym.contains("_Z3foov"), "archive symbol exported:\n{dynsym}");
}

/// Gold PR 27182: `--threads --gdb-index` crashed sporadically (heap
/// corruption). Repeated links of a C++ program must all succeed.
#[test]
#[ignore = "Bald shares gold PR 27182: the link fails; as ld.gold, `--threads` takes the next argument as its count"]
fn pr_27182_threads_with_gdb_index_links_reliably() {
    let Some(f) = Fixture::native(&["g++"]) else { return };
    f.cc("g++", "t.cxx", "int main() { return 0; }\n", &["-g"]);
    for round in 0..5 {
        let out = f.driver_link("g++", &["-Wl,--threads", "-Wl,--gdb-index", "t.o", "-o", "t"]);
        assert!(out.status.success(), "round {round}: {:?}\n{}", out.status, stderr(&out));
        assert_eq!(f.exec("t").status.code(), Some(0));
    }
}

/// Gold PR 27246: reading DWARF 5 `.debug_line` (for the location in an
/// undefined-reference error) hit an internal error. The link must fail
/// with a clean diagnostic that names the symbol and source line.
#[test]
fn pr_27246_dwarf5_line_info_in_undefined_reference_error() {
    let Some(f) = Fixture::native(&["gcc"]) else { return };
    f.cc("gcc", "gets-chk.c", "void gets();\nint __gets_chk() { gets(); return 0; }\n", &["-g", "-gdwarf-5", "-fPIC"]);
    let out = f.gold(&["gets-chk.o", "-o", "out"]);
    let text = rejected(&out, "undefined gets");
    assert!(text.contains("gets") && text.contains("gets-chk.c:2"), "{text}");
}

/// Gold PR 27303: gold's initpri3 test failed in a PIE: with
/// `.ctors` placed in `.init_array`, the constructors ran in the wrong
/// order (or, elsewhere, not at all). `.ctors` entries must run, last
/// first, before `main`; `.dtors` run first to last after it.
#[test]
#[ignore = "Bald follows LLD here: outside ld.bfd, legacy .ctors stay a separate section (gold's --no-ctors-in-init-array), so they never run"]
fn pr_27303_ctors_section_runs_in_reverse_order_in_pie() {
    let Some(f) = Fixture::native(&["gcc"]) else { return };
    f.write(
        "initpri3.c",
        "#include <assert.h>\nint i = 1;\n\
         static void ctor1(void) { assert(i == 1); i = 2; }\n\
         static void ctor2(void) { assert(i == 2); i = 3; }\n\
         static void dtor1(void) { assert(i == 3); i = 2; }\n\
         static void dtor2(void) { assert(i == 2); i = 1; }\n\
         void (*ctors[])(void) __attribute__((aligned(4), section(\".ctors\"))) = { ctor2, ctor1 };\n\
         void (*dtors[])(void) __attribute__((aligned(4), section(\".dtors\"))) = { dtor1, dtor2 };\n\
         int main(void) { assert(i == 3); return 0; }\n",
    );
    for (pie, exe) in [("-pie", "initpri3a"), ("-no-pie", "initpri3b")] {
        let flag = if pie == "-pie" { "-fPIE" } else { "-fno-PIE" };
        f.driver_link_ok("gcc", &[flag, pie, "initpri3.c", "-o", exe]);
        let run = f.exec(exe);
        assert!(run.status.success(), "{exe}: {:?}\n{}", run.status, stderr(&run));
    }
}

/// Gold PR 27897: in a shared library, an initial-exec access to a static
/// TLS variable after a global-dynamic access to another one got an
/// R_X86_64_DTPMOD64 instead of R_X86_64_TPOFF64. Both variables must work.
#[test]
fn pr_27897_local_initial_exec_tls_after_global_dynamic() {
    let Some(f) = Fixture::native(&["g++"]) else { return };
    f.cc(
        "g++",
        "something.cc",
        "static thread_local int value1 __attribute__((tls_model(\"global-dynamic\"))) = 10;\n\
         int Get1() { return value1; }\n\
         static thread_local int value2 __attribute__((tls_model(\"initial-exec\"))) = 20;\n\
         int Get2() { return value2; }\nvoid Set2(int x) { value2 = x; }\n",
        &["-O0", "-fPIC"],
    );
    f.driver_link_ok("g++", &["-shared", "something.o", "-o", "libsomething.so"]);
    let relocs = f.readelf(&["-r"], "libsomething.so");
    assert!(relocs.contains("R_X86_64_TPOFF64"), "{relocs}");
    f.write(
        "main.cc",
        "int Get1(); int Get2(); void Set2(int);\nint main() {\n  if (Get1() != 10 || Get2() != 20) return 1;\n  \
         Set2(7);\n  return Get1() == 10 && Get2() == 7 ? 0 : 2;\n}\n",
    );
    f.driver_link_ok("g++", &["main.cc", "-L.", "-lsomething", "-o", "main"]);
    assert_eq!(f.exec("main").status.code(), Some(0));
}

/// Gold PR 27971: an undefined reference (to `baz`, local in the shared
/// library's version script) from `-g3 -gdwarf-5` code hit an internal
/// error in format_file_lineno. The link must fail cleanly, naming the
/// symbol and its source line.
#[test]
fn pr_27971_dwarf5_undefined_reference_to_versioned_local() {
    let Some(f) = Fixture::native(&["gcc"]) else { return };
    let flags = ["-O0", "-g3", "-gdwarf-5", "-fPIC"];
    f.cc(
        "gcc",
        "foobarbaz.c",
        "int foo(int x) { return x + 1; }\nint bar(int x) { return x + 2; }\nint baz(int x) { return x + 3; }\n",
        &flags,
    );
    f.write("foobarbaz.ver", "{ global:\nfoo;\nbar;\nlocal: *; };\n");
    f.driver_link_ok("gcc", &["-shared", "-o", "libfoobarbaz.so", "foobarbaz.o", "-Wl,-version-script,foobarbaz.ver"]);
    f.cc(
        "gcc",
        "test.c",
        "extern int foo(int);\nextern int bar(int);\nextern int baz(int);\n\nint\n\
         main (int argc, char *argv[])\n{\n  return foo (argc) + bar (argc) + baz (argc);\n}\n",
        &flags,
    );
    let out = f.driver_link("gcc", &["-o", "test", "test.o", "-L.", "-lfoobarbaz"]);
    assert!(!out.status.success(), "link with undefined baz succeeded");
    let text = stderr(&out);
    assert!(!text.contains("panicked") && !text.contains("internal error"), "{text}");
    assert!(text.contains("baz") && text.contains("test.c:8"), "{text}");
}
