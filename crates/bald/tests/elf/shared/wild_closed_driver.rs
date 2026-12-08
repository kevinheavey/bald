//! Reproducers from closed Wild linker issues (github.com/wild-linker/wild)
//! that link C, C++ or Rust through a compiler driver, run against Bald to
//! check that it does not share the bug. Each test names the issue.

use super::*;
use bald_test_support_dynamic::driver::with_bald_in_dir;

fn tool_available(tool: &str) -> bool {
    Command::new(tool).arg("--version").output().is_ok_and(|out| out.status.success())
}

/// Link `args` with `driver -B<bald>` in the test directory and run the
/// result there, returning its exit code and stdout.
fn link_and_run(t: &TestDir, driver: &str, args: &[&str]) -> (Option<i32>, String) {
    with_bald_in_dir(t, driver, &[args, &["-o", "program"]].concat());
    let out = Command::new(t.path("program")).current_dir(t.dir.path()).output().unwrap();
    (out.status.code(), String::from_utf8_lossy(&out.stdout).into_owned())
}

/// Wild #2469: in a non-PIE executable, `&foo` for a shared-library function
/// must be the canonical PLT address the library sees too.
#[test]
fn wild_2469_function_address_matches_shared_library() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    write(&t, "lib.c", "void foo(void) {}\nvoid *addr_in_lib(void) { return (void *)&foo; }\n");
    checked(Command::new("cc").args(["-shared", "-fPIC", "lib.c", "-o", "libfoo.so"]).current_dir(t.dir.path()));
    write(
        &t,
        "main.c",
        "void foo(void);\nvoid *addr_in_lib(void);\nint main(void) { return (void *)&foo == addr_in_lib() ? 0 : 1; }\n",
    );
    let (code, _) = link_and_run(&t, "cc", &["-no-pie", "-fno-pic", "main.c", "-L.", "-lfoo", "-Wl,-rpath,$ORIGIN"]);
    assert_eq!(code, Some(0));
}

/// Wild #2358: a static library in an earlier `-L` directory must win over a
/// shared one in a later directory.
#[test]
fn wild_2358_library_search_goes_directory_by_directory() {
    if !elf_x86_64_host() {
        return;
    }
    let mut t = TestDir::new();
    std::fs::create_dir_all(t.path("static")).unwrap();
    std::fs::create_dir_all(t.path("shared")).unwrap();
    let foo = compile_with(&t, "cc", &["-fPIC"], "foo_static.c", "int foo(void) { return 42; }\n");
    let archive = t.archive("libfoo.a", &[&foo], "crs");
    std::fs::rename(archive, t.path("static/libfoo.a")).unwrap();
    write(&t, "foo_shared.c", "int foo(void) { return 37; }\n");
    checked(
        Command::new("cc")
            .args(["-shared", "-fPIC", "foo_shared.c", "-o", "shared/libfoo.so"])
            .current_dir(t.dir.path()),
    );
    write(&t, "main.c", "int foo(void);\nint main(void) { return foo(); }\n");
    let (code, _) = link_and_run(&t, "cc", &["main.c", "-Lstatic", "-Lshared", "-lfoo", "-Wl,-rpath,$ORIGIN/shared"]);
    assert_eq!(code, Some(42));
}

/// Wild #2240: a large `.tbss` overlapped `.init_array` and the program
/// crashed before `main`.
#[test]
fn wild_2240_large_tbss_does_not_overlap_init_array() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    write(
        &t,
        "main.c",
        "static __thread volatile unsigned char tls_zeros[0x22000];\nstatic volatile int constructor_ran;\n__attribute__((constructor)) static void init(void) { constructor_ran = 1; }\nint main(void) {\n  if (constructor_ran != 1) return 1;\n  if (tls_zeros[0] || tls_zeros[sizeof tls_zeros - 1]) return 2;\n  return 0;\n}\n",
    );
    for mode in ["-pie", "-no-pie"] {
        assert_eq!(link_and_run(&t, "gcc", &["-O3", mode, "main.c"]).0, Some(0), "{mode}");
    }
}

/// Wild #2113: `--compress-debug-sections` broke `.debug_str_offsets`
/// relocations in a large object ("Failed to find merge-string").
#[test]
fn wild_2113_compress_debug_sections_with_many_strings() {
    if !elf_x86_64_host() || !tool_available("clang") {
        return;
    }
    let t = TestDir::new();
    let mut source: String = (0..10000).map(|i| format!("int f{i}(int x) {{ return x + {i}; }}\n")).collect();
    source.push_str("int main(void) { return 0; }\n");
    compile_with(&t, "clang", &["-g"], "big.c", &source);
    let linker = bald_as(t.dir.path(), "ld.lld");
    checked(
        Command::new("clang")
            .arg(format!("--ld-path={}", linker.display()))
            .args(["big.o", "-o", "program", "-Wl,--compress-debug-sections=zlib"])
            .current_dir(t.dir.path()),
    );
    assert_eq!(run(&t.path("program")).status.code(), Some(0));
    assert!(readelf_ok(&["-SW"], &t.path("program")).contains(".debug_info"));
}

/// Wild #2112: `--compress-debug-sections` left no room for rustc's
/// allocated `.debug_gdb_scripts`.
#[test]
fn wild_2112_compressed_debug_link_with_gdb_scripts_section() {
    if !elf_x86_64_host() || !tool_available("rustc") {
        return;
    }
    let t = TestDir::new();
    write(&t, "viz.gdb", "x\n");
    write(&t, "viz.rs", "#![debugger_visualizer(gdb_script_file = \"viz.gdb\")]\nfn main() {}\n");
    let linker = bald_as(t.dir.path(), "ld");
    checked(
        Command::new("rustc")
            .args(["--edition", "2021", "-g", "viz.rs", "-o", "viz", "-Clinker=cc"])
            .arg(format!("-Clink-arg=-B{}", linker.parent().unwrap().display()))
            .arg("-Clink-arg=-Wl,--compress-debug-sections=zlib")
            .current_dir(t.dir.path()),
    );
    assert_eq!(run(&t.path("viz")).status.code(), Some(0));
    assert!(readelf_ok(&["-SW"], &t.path("viz")).contains(".debug_gdb_scripts"));
}

/// Wild #1149: a 32-bit PC-relative relocation that overflows must be
/// reported, not silently truncated.
#[test]
fn wild_1149_overflowing_pc32_relocation_is_reported() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    write(&t, "a.c", "char a[1u << 31];\nextern char b[];\nint main(void) { return a[1] + b[2]; }\n");
    write(&t, "b.c", "char b[1u << 31];\nextern char a[];\nint g(void) { return a[3] + b[4]; }\n");
    let out = with_bald("cc", &t).args(["-no-pie", "a.c", "b.c", "-o", "program"]).current_dir(t.dir.path()).output();
    let out = out.unwrap();
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(!out.status.success() && stderr.contains("R_X86_64_PC32"), "{stderr}");
    assert!(!stderr.contains("panicked"), "{stderr}");
}

/// Wild #1457: `-Wl,--version` printed the version but then went on to fail
/// the link.
#[test]
fn wild_1457_version_option_stops_the_link() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let out = with_bald_in_dir(&t, "cc", &["-Wl,--version"]);
    assert!(String::from_utf8_lossy(&out.stdout).contains("bald"));
}

/// Wild #1405: `--version > /dev/full` panicked on the write error.
#[test]
fn wild_1405_write_error_on_stdout_does_not_panic() {
    if !elf_x86_64_host() || !Path::new("/dev/full").exists() {
        return;
    }
    for option in ["--version", "--help"] {
        let full = std::fs::OpenOptions::new().write(true).open("/dev/full").unwrap();
        let out = Command::new(bald_bfd_executable()).arg(option).stdout(full).output().unwrap();
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(matches!(out.status.code(), Some(0 | 1)) && !stderr.contains("panicked"), "{option}: {stderr}");
    }
}

/// Wild #1356: `objcopy --only-keep-debug` complained that notes could not be
/// allocated in their segment.
#[test]
fn wild_1356_objcopy_only_keep_debug_accepts_note_layout() {
    if !elf_x86_64_host() || !tool_available("objcopy") {
        return;
    }
    let t = TestDir::new();
    write(&t, "a.c", "int main(void) { return 0; }\n");
    with_bald_in_dir(&t, "gcc", &["a.c", "-o", "program"]);
    let out = checked(
        Command::new("objcopy").args(["--only-keep-debug", "program", "program.debug"]).current_dir(t.dir.path()),
    );
    assert!(out.stderr.is_empty(), "{}", String::from_utf8_lossy(&out.stderr));
}

/// Wild #1325: with `--no-allow-shlib-undefined`, a shared library whose
/// SONAME differs from its file name does not satisfy another library's
/// DT_NEEDED, so the undefined reference must be reported.
#[test]
fn wild_1325_shlib_undefined_check_uses_soname() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    write(&t, "foo.c", "void foo(void) {}\n");
    write(&t, "bar.c", "void foo(void);\nvoid bar(void) { foo(); }\n");
    write(&t, "empty.c", "");
    write(&t, "main.c", "void bar(void);\nint main(void) { bar(); return 0; }\n");
    with_bald_in_dir(&t, "cc", &["-shared", "-fPIC", "foo.c", "-o", "libfoo.so", "-Wl,-soname=libfoo.0"]);
    with_bald_in_dir(&t, "cc", &["-shared", "-fPIC", "bar.c", "-o", "libbar.so", "-L.", "-lfoo"]);
    with_bald_in_dir(&t, "cc", &["-shared", "-fPIC", "empty.c", "-o", "libfoo.so", "-Wl,-soname=libfoo.0"]);
    let out = with_bald("cc", &t)
        .args(["main.c", "-o", "program", "-Wl,--no-allow-shlib-undefined", "-L.", "-lfoo", "-lbar"])
        .current_dir(t.dir.path())
        .output()
        .unwrap();
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(!out.status.success() && stderr.contains("foo"), "{stderr}");
}

/// Wild #1298: a C++ throw through a frame with a destructor aborted.
#[test]
fn wild_1298_exception_runs_destructors() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    write(
        &t,
        "throw.cc",
        "unsigned int d = 0;\nstruct S { S() { d++; } S(const S &) { d++; } ~S() { d--; } };\nvoid foo(int i) { if (i == 0) throw 3; S d; throw 3; }\nint main() { try { foo(1); } catch (...) {} if (d) __builtin_abort(); }\n",
    );
    for mode in ["-no-pie", "-pie"] {
        assert_eq!(link_and_run(&t, "g++", &[mode, "throw.cc"]).0, Some(0), "{mode}");
    }
}

/// Wild #1679: COMMON symbols in a shared library were left undefined in
/// `.dynsym` instead of being allocated in `.bss`.
#[test]
fn wild_1679_common_symbols_are_defined_in_shared_library() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    write(&t, "one.c", "extern int data[];\nint data[100];\nint *address(void) { return data; }\n");
    write(&t, "two.c", "extern int data[];\nint data[10];\n");
    with_bald_in_dir(&t, "cc", &["-fcommon", "-fPIC", "-shared", "-Wl,-z,now", "one.c", "two.c", "-o", "libdata.so"]);
    let symbols = readelf_ok(&["--dyn-syms", "-W"], &t.path("libdata.so"));
    let line = symbols.lines().find(|line| line.ends_with(" data")).unwrap_or_else(|| panic!("{symbols}"));
    let fields: Vec<&str> = line.split_whitespace().collect();
    assert_eq!(fields[2], "400", "{line}");
    assert_ne!(fields[6], "UND", "{line}");
}

/// Wild #968: `.symver foo@@VERS_2.0` with a version script must give `foo`
/// version VERS_2.0, not a symbol literally named `foo@@VERS_2.0`.
#[test]
fn wild_968_default_symver_with_version_script() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    write(&t, "script.txt", "VERS_2.0 {\n};\n");
    write(
        &t,
        "symver.c",
        "void implementation(void) { __builtin_printf(\"new_foo called\\n\"); }\n__asm__(\".symver implementation,foo@@VERS_2.0\");\n",
    );
    with_bald_in_dir(&t, "cc", &["symver.c", "-shared", "-fPIC", "-Wl,--version-script=script.txt", "-o", "libx.so"]);
    let versions = readelf_ok(&["-VW"], &t.path("libx.so"));
    assert!(versions.contains("VERS_2.0"), "{versions}");
    write(&t, "main.c", "void foo(void);\nint main(void) { foo(); return 0; }\n");
    let (code, stdout) = link_and_run(&t, "cc", &["main.c", "-L.", "-lx", "-Wl,-rpath,$ORIGIN"]);
    assert_eq!((code, stdout.as_str()), (Some(0), "new_foo called\n"));
}

/// Wild #882: local-dynamic TLS in an executable read the wrong offset.
#[test]
fn wild_882_local_dynamic_tls_in_executable() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    write(&t, "t.c", "_Thread_local long foo = 42;\nint main(void) { __builtin_printf(\"%ld\\n\", foo); return 0; }\n");
    for mode in ["-no-pie", "-pie"] {
        let (code, stdout) = link_and_run(&t, "gcc", &[mode, "-fPIC", "-ftls-model=local-dynamic", "t.c"]);
        assert_eq!((code, stdout.as_str()), (Some(0), "42\n"), "{mode}");
    }
}

/// Wild #24: section-plus-addend references into merged string sections
/// resolved to the wrong string.
#[test]
fn wild_24_merged_string_section_relocations() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    write(
        &t,
        "a.cc",
        "#include <iostream>\nusing namespace std;\nvoid bar();\nvoid foo() { cout << \"a\" << \":\" << \"b\" << \":\" << \"c\" << endl; }\nint main() { foo(); bar(); return 0; }\n",
    );
    write(
        &t,
        "b.cc",
        "#include <iostream>\nusing namespace std;\nvoid bar() { cout << \"a2\" << \":\" << \"b2\" << \":\" << \"c2\" << endl; }\n",
    );
    for mode in ["-no-pie", "-pie"] {
        let (code, stdout) = link_and_run(&t, "g++", &["-O2", mode, "a.cc", "b.cc"]);
        assert_eq!((code, stdout.as_str()), (Some(0), "a:b:c\na2:b2:c2\n"), "{mode}");
    }
}

/// Wild #296: an unreferenced ifunc with a static resolver failed to link.
#[test]
fn wild_296_unreferenced_ifunc() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    write(
        &t,
        "ifunc.c",
        "static int return10(void) { return 10; }\nint compute_value10(void) __attribute__((ifunc(\"resolve_compute_value10\")));\nstatic void *resolve_compute_value10(void) { return (void *)return10; }\n",
    );
    write(&t, "main.c", "int main(void) { return 0; }\n");
    for mode in ["-pie", "-no-pie"] {
        assert_eq!(link_and_run(&t, "gcc", &[mode, "ifunc.c", "main.c"]).0, Some(0), "{mode}");
    }
}

/// Wild #580: a data pointer to an ifunc in a PIE failed with an
/// insufficient `.rela.dyn` allocation; its value must equal `&bar`.
#[test]
fn wild_580_data_pointer_to_ifunc() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    write(
        &t,
        "ifunc.c",
        "void foo(void) {}\nint bar(void) __attribute__((ifunc(\"resolve_bar\")));\nvoid *resolve_bar(void) { return foo; }\nvoid *bar2 = bar;\nint main(void) { return (void *)bar == bar2 ? 0 : 1; }\n",
    );
    for (mode, pic) in [("-pie", "-fPIC"), ("-no-pie", "-fno-pic")] {
        assert_eq!(link_and_run(&t, "gcc", &[mode, pic, "ifunc.c"]).0, Some(0), "{mode}");
    }
}

/// Wild #101 and #89: absolute relocations in non-PIC code linked as a PIE
/// produced a crashing binary (or an internal error) instead of a diagnostic.
#[test]
fn wild_101_89_non_pic_code_in_pie_is_diagnosed_or_works() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    write(
        &t,
        "main.cc",
        "#include <iostream>\nint main(int argc, char *argv[]) { std::cout << \"hello: \" << argv[0] << std::endl; }\n",
    );
    for (driver, args) in [("gcc", &["-x", "c", "-no-pie", "-Wl,--pie"][..]), ("g++", &["-fno-pie", "-pie"][..])] {
        let source = if driver == "gcc" { "c.c" } else { "main.cc" };
        write(&t, "c.c", "int main(void) { return 0; }\n");
        let out =
            with_bald(driver, &t).args(args).arg(source).args(["-o", "program"]).current_dir(t.dir.path()).output();
        let out = out.unwrap();
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(!stderr.contains("panicked") && !stderr.contains("internal error"), "{stderr}");
        if out.status.success() {
            assert_eq!(run(&t.path("program")).status.code(), Some(0), "{driver} {args:?}");
        }
        let _ = std::fs::remove_file(t.path("program"));
    }
}

/// Wild #761: `.preinit_array` must sit with the other init arrays inside
/// RELRO, and run.
#[test]
fn wild_761_preinit_array_runs_and_is_in_relro() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    write(
        &t,
        "main.cc",
        "int exit_code;\n__attribute__((constructor)) void init() {}\n__attribute__((destructor)) void fini() {}\nextern \"C\" void preinit() { exit_code = 42; }\nint foo() { throw 12; }\nint main() { try { foo(); } catch (int) {} return exit_code; }\n",
    );
    write(
        &t,
        "preinit.s",
        ".globl preinit\n.section .preinit_array,\"aw\",@preinit_array\n.p2align 3\n.quad preinit\n",
    );
    let (code, _) = link_and_run(&t, "g++", &["-no-pie", "-Wl,-z,relro", "main.cc", "preinit.s"]);
    assert_eq!(code, Some(42));
    let segments = readelf_ok(&["-lW"], &t.path("program"));
    let relro_index = segments
        .lines()
        .filter(|line| line.trim_start().starts_with(|c: char| c.is_ascii_uppercase()))
        .skip_while(|line| !line.contains("Type"))
        .skip(1)
        .position(|line| line.contains("GNU_RELRO"))
        .unwrap_or_else(|| panic!("{segments}"));
    let mapping = segments
        .lines()
        .skip_while(|line| !line.contains("Section to Segment"))
        .find(|line| line.trim_start().starts_with(&format!("{relro_index:02} ")))
        .unwrap_or_else(|| panic!("{segments}"));
    assert!(mapping.contains(".preinit_array"), "{segments}");
}

/// Wild #729: a version script on a single line failed to parse.
#[test]
fn wild_729_single_line_version_script() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    write(&t, "one.map", "LLVM_21.0 { global: *; };");
    write(&t, "f.c", "int f(void) { return 1; }\n");
    with_bald_in_dir(&t, "cc", &["-shared", "-fPIC", "-Wl,--version-script=one.map", "f.c", "-o", "libf.so"]);
    let symbols = readelf_ok(&["--dyn-syms", "-W"], &t.path("libf.so"));
    assert!(symbols.contains("f@@LLVM_21.0"), "{symbols}");
}

/// Wild #615: repeated `-rpath` options must all be kept, joined with ':'.
#[test]
fn wild_615_repeated_rpath_options_are_joined_with_colons() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    write(&t, "f.c", "int f(void) { return 1; }\n");
    with_bald_in_dir(
        &t,
        "cc",
        &["-shared", "-fPIC", "f.c", "-o", "libf.so", "-Wl,-rpath,$ORIGIN/", "-Wl,-rpath,$ORIGIN/../lib"],
    );
    let dynamic = readelf_ok(&["-dW"], &t.path("libf.so"));
    assert!(dynamic.contains("[$ORIGIN/:$ORIGIN/../lib]"), "{dynamic}");
}

/// Wild #578: `-L=dir` with a relative directory is relative to `--sysroot`.
#[test]
fn wild_578_sysroot_relative_library_directory() {
    if !elf_x86_64_host() {
        return;
    }
    let mut t = TestDir::new();
    std::fs::create_dir_all(t.path("root/foo/bar")).unwrap();
    let member = compile_with(&t, "cc", &[], "a.c", "int fa(void) { return 3; }\n");
    let archive = t.archive("libfoo.a", &[&member], "crs");
    std::fs::rename(archive, t.path("root/foo/bar/libfoo.a")).unwrap();
    write(&t, "main.c", "int fa(void);\nint main(void) { return fa(); }\n");
    let (code, _) = link_and_run(&t, "cc", &["main.c", "-Wl,--sysroot=root/", "-Wl,-L=foo/bar", "-lfoo"]);
    assert_eq!(code, Some(3));
}

/// Wild #448: libstdc++'s TLS descriptors and a TLS GD object together
/// overflowed the GOT allocation.
#[test]
fn wild_448_call_once_with_mixed_tls_dialects() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let body = |name: &str, text: &str| {
        format!(
            "#include <iostream>\n#include <mutex>\nvoid {name}() {{ static std::once_flag flag; std::call_once(flag, []() {{ std::cout << \"{text}\\n\"; }}); }}\n"
        )
    };
    compile_with(
        &t,
        "g++",
        &["-mtls-dialect=gnu2", "-ftls-model=global-dynamic", "-fpic"],
        "once.cc",
        &body("foo", "once"),
    );
    compile_with(&t, "g++", &[], "once2.cc", &body("bar", "once2"));
    write(&t, "main.cc", "void foo();\nvoid bar();\nint main() { foo(); bar(); return 0; }\n");
    let (code, stdout) = link_and_run(&t, "g++", &["main.cc", "once.o", "once2.o"]);
    assert_eq!((code, stdout.as_str()), (Some(0), "once\nonce2\n"));
}

/// Wild #3124: `--gc-sections` dropped the `__patchable_function_entries`
/// records of live functions.
#[test]
fn wild_3124_gc_keeps_patchable_function_entries_of_live_code() {
    if !elf_x86_64_host() {
        return;
    }
    let source = "static __attribute__((noinline, used)) int dead(void) { return 7; }\n__attribute__((noinline, used)) int live(void) { return 42; }\nint _start(void) { return live() == 42 ? 0 : 1; }\n";
    for compiler in ["gcc", "clang"] {
        if !tool_available(compiler) {
            continue;
        }
        let t = TestDir::new();
        let object =
            compile_with(&t, compiler, &["-O0", "-ffunction-sections", "-fpatchable-function-entry=2"], "p.c", source);
        let out = t.path("out");
        checked(
            Command::new(bald_bfd_executable())
                .args(["-e", "_start", "--gc-sections"])
                .arg(&object)
                .arg("-o")
                .arg(&out),
        );
        let headers = readelf_ok(&["-SW"], &out);
        let line = headers
            .lines()
            .find(|line| line.contains("__patchable_function_entries"))
            .unwrap_or_else(|| panic!("{compiler}: {headers}"));
        let size = line.split(']').nth(1).unwrap().split_whitespace().nth(4).unwrap();
        assert_eq!(size, "000010", "{compiler}: {line}");
    }
}

/// Wild #2921: a `--defsym` alias in an executable was exported without
/// `--export-dynamic`, and so interposed a plugin's own definition.
#[test]
fn wild_2921_defsym_alias_is_not_exported() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    write(&t, "plugin.c", "int prov(void) { return 31; }\nint plugin_call(void) { return prov(); }\n");
    checked(Command::new("cc").args(["-fPIC", "-shared", "plugin.c", "-o", "plugin.so"]).current_dir(t.dir.path()));
    write(
        &t,
        "main.c",
        "#include <dlfcn.h>\nint w(void) { return 2; }\nint main(void) {\n  void *h = dlopen(\"./plugin.so\", RTLD_NOW);\n  if (!h) return 98;\n  int (*f)(void) = (int (*)(void))dlsym(h, \"plugin_call\");\n  return f ? f() : 99;\n}\n",
    );
    let (code, _) = link_and_run(&t, "cc", &["-pie", "-fPIE", "main.c", "-Wl,--defsym=prov=w", "-ldl"]);
    assert_eq!(code, Some(31));
    let symbols = readelf_ok(&["--dyn-syms", "-W"], &t.path("program"));
    assert!(!symbols.lines().any(|line| line.ends_with(" prov")), "{symbols}");
}

/// Wild #2920: an exact `--dynamic-list` entry must make a default-version
/// `.symver` definition preemptible, as LLD and mold do. GNU ld 2.44 binds
/// the exact entry locally and lets the wildcard one be preempted; Bald's GNU
/// personality follows it.
#[test]
fn wild_2920_exact_dynamic_list_entry_matches_symver_definition() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let flags = ["-O1", "-fPIC"];
    let call = compile_with(&t, "cc", &flags, "call.c", "int f0(void);\nint call_f0(void) { return f0(); }\n");
    let def = compile_with(
        &t,
        "cc",
        &flags,
        "def.c",
        "int f0_impl(void) { return 45; }\n__asm__(\".symver f0_impl, f0@@V1\");\n",
    );
    compile_with(&t, "cc", &flags, "pre.c", "int f0(void) { return 11; }\n");
    checked(Command::new("cc").args(["-shared", "pre.o", "-o", "pre.so"]).current_dir(t.dir.path()));
    write(&t, "versions.map", "V1 { global: f0; call_f0; local: *; };\n");
    write(&t, "exact.list", "{ f0; };\n");
    write(&t, "wildcard.list", "{ f0*; };\n");
    write(&t, "main.c", "int call_f0(void);\nint main(void) { return call_f0(); }\n");
    let lld = bald_as(t.dir.path(), "ld.lld");
    for (linker, list, expected) in
        [(&lld, "exact", 11), (&bald_bfd_executable(), "exact", 45), (&bald_bfd_executable(), "wildcard", 11)]
    {
        let library = t.path("libdef.so");
        checked(
            Command::new(linker)
                .args(["-shared", "--version-script"])
                .arg(t.path("versions.map"))
                .arg("--dynamic-list")
                .arg(t.path(&format!("{list}.list")))
                .arg(&def)
                .arg(&call)
                .arg("-o")
                .arg(&library),
        );
        checked(
            Command::new("cc")
                .args(["main.c", "libdef.so", "-Wl,-rpath,$ORIGIN", "-o", "main"])
                .current_dir(t.dir.path()),
        );
        let out = Command::new(t.path("main")).env("LD_PRELOAD", t.path("pre.so")).output().unwrap();
        assert_eq!(out.status.code(), Some(expected), "{} {list}", linker.display());
    }
}

/// Wild #2997: the crtbegin/crtend `.ctors` marker words were copied into
/// `.init_array`, and the program crashed before `main`. GNU ld moves other
/// `.ctors` into `.init_array`; LLD leaves them all in `.ctors`.
#[test]
fn wild_2997_ctors_markers_stay_out_of_init_array() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    std::fs::create_dir_all(t.path("crt")).unwrap();
    let marker = |word: &str| {
        format!(
            ".section .ctors,\"aw\",@progbits\n.p2align 3\n.quad {word}\n.section .dtors,\"aw\",@progbits\n.p2align 3\n.quad {word}\n.section .note.GNU-stack,\"\",@progbits\n"
        )
    };
    compile_with(&t, "cc", &[], "crt/crtbegin.s", &marker("-1"));
    compile_with(&t, "cc", &[], "crt/crtend.s", &marker("0"));
    compile_with(
        &t,
        "cc",
        &["-O2", "-fPIE"],
        "legacy.c",
        "#include <stdio.h>\nstatic void legacy_ctor(void) { puts(\"legacy ctor ran\"); }\n__attribute__((section(\".ctors\"), used)) static void (*const legacy_ctor_ptr)(void) = legacy_ctor;\n",
    );
    compile_with(
        &t,
        "cc",
        &["-O2", "-fPIE"],
        "main.c",
        "#include <stdio.h>\nint main(void) { puts(\"main ran\"); return 0; }\n",
    );
    let inputs = ["-pie", "crt/crtbegin.o", "main.o", "legacy.o", "crt/crtend.o"];
    let (code, stdout) = link_and_run(&t, "cc", &inputs);
    assert_eq!((code, stdout.as_str()), (Some(0), "legacy ctor ran\nmain ran\n"));
    if !tool_available("clang") {
        return;
    }
    let linker = bald_as(t.dir.path(), "ld.lld");
    checked(
        Command::new("clang")
            .arg(format!("--ld-path={}", linker.display()))
            .args(inputs)
            .args(["-o", "lld-program"])
            .current_dir(t.dir.path()),
    );
    assert_eq!(run(&t.path("lld-program")).status.code(), Some(0));
}

/// Wild #2917: a native weak definition overrode a strong LTO definition.
#[test]
fn wild_2917_strong_lto_definition_beats_native_weak() {
    if !elf_x86_64_host() || !clang_llvmgold_available() {
        return;
    }
    let t = TestDir::new();
    compile_with(
        &t,
        "clang",
        &["-O2"],
        "weak.c",
        "__attribute__((weak)) int weak_fn(void) { return 1; }\nint target(void) { return weak_fn(); }\n",
    );
    compile_with(&t, "clang", &["-O2"], "main.c", "int target(void);\nint main(void) { return target(); }\n");
    compile_with(&t, "clang", &["-O2", "-flto"], "strong.c", "int weak_fn(void) { return 2; }\n");
    let linker = bald_as(t.dir.path(), "ld.lld");
    for order in [["main.o", "weak.o", "strong.o"], ["strong.o", "main.o", "weak.o"]] {
        checked(
            Command::new("clang")
                .args(["-flto", "-no-pie", &format!("--ld-path={}", linker.display())])
                .args(order)
                .args(["-o", "program"])
                .current_dir(t.dir.path()),
        );
        assert_eq!(run(&t.path("program")).status.code(), Some(2), "{order:?}");
    }
}

/// Wild #3006: a ThinLTO backend error on a worker thread was ignored, and
/// the link exited 0 with an output.
#[test]
fn wild_3006_thinlto_backend_error_fails_the_link() {
    if !elf_x86_64_host() || !clang_llvmgold_available() {
        return;
    }
    let t = TestDir::new();
    let mut objects = Vec::new();
    for i in 0..8 {
        let bad = if i == 7 { "__asm__ volatile(\"bogus_insn\");" } else { "" };
        let source = format!(
            "int g{i}(int x) {{ int s = 0; for (int k = 0; k < x; k++) s += k * {}; return s; }}\nvoid bad{i}(void) {{ {bad} }}\n",
            i + 1
        );
        objects.push(compile_with(&t, "clang", &["-O2", "-flto=thin"], &format!("u{i}.c"), &source));
    }
    let mut main = String::from("int main(int argc, char **argv) { long s = 0;\n");
    let mut decls = String::new();
    for i in 0..8 {
        decls.push_str(&format!("int g{i}(int);\nvoid bad{i}(void);\n"));
        main.push_str(&format!("s += g{i}(argc + {i}); bad{i}();\n"));
    }
    main.push_str("return (int)s; }\n");
    objects.push(compile_with(&t, "clang", &["-O2", "-flto=thin"], "main.c", &format!("{decls}{main}")));
    let linker = bald_as(t.dir.path(), "ld.lld");
    let out = Command::new("clang")
        .args(["-flto=thin", &format!("--ld-path={}", linker.display()), "-Wl,-plugin-opt=jobs=8", "-o"])
        .arg(t.path("program"))
        .args(&objects)
        .output()
        .unwrap();
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(!out.status.success() && stderr.contains("bogus_insn"), "{stderr}");
    assert!(!t.path("program").exists());
}

/// Wild #2734: a TLS descriptor (`-mtls-dialect=gnu2`) access to a
/// `thread_local` object read the wrong slot when another TLS object came
/// first.
#[test]
fn wild_2734_tlsdesc_thread_local_after_other_tls() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    compile_with(
        &t,
        "g++",
        &["-O2", "-fPIC", "-mtls-dialect=gnu2"],
        "lib.cc",
        "struct Info { int held = 0; int tags = 0; long times[3]; const void *locks[8]; Info() {} };\nstatic Info &info() { thread_local Info t; return t; }\nextern \"C\" void on_locked(const void *l) { Info &t = info(); t.locks[t.held++] = l; }\nextern \"C\" int about_to_unlock() { Info &t = info(); return t.held--; }\n",
    );
    compile_with(&t, "g++", &["-O2"], "pad.cc", "thread_local char pad = 0;\n");
    compile_with(
        &t,
        "g++",
        &["-O2"],
        "main.cc",
        "extern \"C\" void on_locked(const void *);\nextern \"C\" int about_to_unlock();\nextern thread_local char pad;\nint main() { pad = 1; on_locked(nullptr); return about_to_unlock() == 1 ? 0 : 1; }\n",
    );
    assert_eq!(link_and_run(&t, "g++", &["-pie", "main.o", "lib.o", "pad.o"]).0, Some(0));
}

/// Wild #2616 and #2578: an over-aligned `.tbss` after `.tdata` misplaced
/// the TLS image, with compressed debug sections and in static links.
#[test]
fn wild_2616_2578_overaligned_tbss_after_tdata() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    write(
        &t,
        "t.c",
        "static __thread volatile long a = 0x1122334455667788;\nstatic __thread volatile _Alignas(256) unsigned char b[3];\nint main(void) { return a != 0x1122334455667788 || b[0] || b[2]; }\n",
    );
    for args in
        [&["-g", "-Wl,--compress-debug-sections=zlib"][..], &["-g", "-Wl,--compress-debug-sections=zstd"], &["-static"]]
    {
        let probe =
            with_bald("cc", &t).args(args).args(["t.c", "-o", "program"]).current_dir(t.dir.path()).output().unwrap();
        if !probe.status.success() {
            let stderr = String::from_utf8_lossy(&probe.stderr);
            assert!(!stderr.contains("panicked"), "{args:?}: {stderr}");
            eprintln!("skipping {args:?}: {stderr}");
            continue;
        }
        assert_eq!(run(&t.path("program")).status.code(), Some(0), "{args:?}");
    }
}

/// Wild #2579: a data reference from a non-PIC executable to a shared
/// library's object needs a copy relocation with the library's value.
#[test]
fn wild_2579_copy_relocation_for_data_reference() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let provider = compile_with(&t, "cc", &[], "lib.s", ".data\n.globl v\n.type v,@object\n.size v, 4\nv:\n.long 7\n");
    checked(Command::new(bald_bfd_executable()).arg("-shared").arg(&provider).arg("-o").arg(t.path("librepro.so")));
    let main = compile_with(
        &t,
        "cc",
        &[],
        "main.s",
        ".data\np:\n.long v\n.text\n.globl _start\n_start:\nmov p(%rip), %eax\nmov (%rax), %edi\nmov $60, %eax\nsyscall\n",
    );
    for linker in [bald_bfd_executable(), bald_as(t.dir.path(), "ld.lld")] {
        let out = t.path("program");
        checked(
            Command::new(&linker)
                .args(["--dynamic-linker=/lib64/ld-linux-x86-64.so.2", "-rpath", "$ORIGIN"])
                .arg(&main)
                .arg(t.path("librepro.so"))
                .arg("-o")
                .arg(&out),
        );
        assert_eq!(run(&out).status.code(), Some(7), "{}", linker.display());
        assert!(readelf_ok(&["-rW"], &out).contains("R_X86_64_COPY"));
    }
}

/// Wild #2810: `.rodata` took `sh_entsize` (and merge flags) from only one
/// group of inputs, producing ELF that elfutils rejects.
#[test]
fn wild_2810_rodata_entsize_is_consistent() {
    if !elf_x86_64_host() || !tool_available("eu-elflint") || !tool_available("eu-strip") {
        return;
    }
    let t = TestDir::new();
    write(
        &t,
        "a.c",
        "#include <stdio.h>\nstatic const int table[] = {1, 2, 3, 5, 7};\nextern double scale(double);\nint main(int argc, char **argv) {\n  printf(\"hello world %s %d %f\\n\", argv[0], table[argc % 5], scale(argc));\n  return 0;\n}\n",
    );
    write(&t, "b.c", "double scale(double x) { return x * 3.14159265358979; }\n");
    checked(Command::new("gcc").args(["-O2", "-g", "-c", "a.c", "b.c"]).current_dir(t.dir.path()));
    for (name, lld) in [("gnu", false), ("lld", true)] {
        let mut command = if lld {
            let linker = bald_as(t.dir.path(), "ld.lld");
            let mut command = Command::new("gcc");
            command.arg(format!("-B{}", linker.parent().unwrap().display())).arg("-fuse-ld=lld");
            command
        } else {
            with_bald("gcc", &t)
        };
        checked(command.args(["a.o", "b.o", "-o", name]).current_dir(t.dir.path()));
        let lint = checked(Command::new("eu-elflint").args(["--gnu-ld", name]).current_dir(t.dir.path()));
        assert!(
            String::from_utf8_lossy(&lint.stdout).contains("No errors"),
            "{name}: {}",
            String::from_utf8_lossy(&lint.stdout)
        );
        checked(Command::new("eu-strip").args(["-o", &format!("{name}.stripped"), name]).current_dir(t.dir.path()));
    }
}
