#![cfg(target_os = "linux")]

use crate::support::{MAIN_CALLS_P2, MAIN_PRINTS_ONLY, ProvideCase};
use bald_test_support_drivers::{CheckedCommand, command_in};
use bald_test_support_host_tools::{have, ok};
use std::process::Command;

/// GNU ld treats the IR object's reference to `f0` like a native one: the
/// PROVIDE is active at its script position, `libz.a(a00.o)` is still
/// extracted for `f0` and its constructor runs, and the final `f0` is the
/// PROVIDE's `m_a13`. GNU ld 2.44 prints `ctor a00` and `m_a13`, exactly as
/// for a native `main.o`.
#[test]
fn gnu_lto_reference_before_a_provide_keeps_the_provide_value() {
    let Some(case) = have(&["gcc", "ar"]).then(ProvideCase::new) else { return };
    bald_test_support_host_tools::skip_unless!(case.gcc_lto(&[]));
    case.provide_default(&["-flto"]);
    let args = ["-O1", "-flto", "main.o", "alias.ld", "m.o", "libz.a"];
    if case.reference_gnu() {
        assert_eq!(case.link_and_run("gcc", "ref", false, &args).as_deref(), Ok("ctor a00\nm_a13\n"), "GNU ld 2.44");
    }
    assert_eq!(
        case.link_and_run("gcc", "bald", false, &args).as_deref(),
        Ok("ctor a00\nm_a13\n"),
        "an IR reference to f0 before the script activates the PROVIDE like a native one"
    );
}

/// GNU ld 2.44 prints `ctor a00` and `m_a13` (also with the PROVIDE outside
/// the `SECTIONS` block, or with `m_a13` in the same archive member as
/// `f0`). With the script after the archive both agree.
#[test]
fn gnu_insert_script_provide_before_an_archive_definition_keeps_its_value() {
    let Some(case) = have(&["gcc", "ar"]).then(ProvideCase::new) else { return };
    case.provide_default(&[]);
    case.write(
        "ins.ld",
        "SECTIONS\n{\n  .text.extra : { *(.text.extra) }\n  PROVIDE(f0 = m_a13);\n}\nINSERT AFTER .text;\n",
    );
    let args = ["main.o", "-Wl,-T,ins.ld", "m.o", "libz.a"];
    if case.reference_gnu() {
        assert_eq!(case.link_and_run("gcc", "ref", false, &args).as_deref(), Ok("ctor a00\nm_a13\n"), "GNU ld 2.44");
    }
    assert_eq!(
        case.link_and_run("gcc", "bald", false, &args).as_deref(),
        Ok("ctor a00\nm_a13\n"),
        "the INSERT script's PROVIDE is folded at its position like an implicit script's"
    );
}

/// LLD 23 puts a shared library's undefined references, weak ones included,
/// in the symbol table, so `hook` is referenced and undefined and the
/// PROVIDE is used; its read of `board_hook` extracts `libbsp.a(bsp.o)`. LLD
/// links, exports `hook` and the program prints `hook 42`, `ctor bsp` and
/// `main` (also with the script after the libraries). board_hook : 0)` it
/// links but leaves `bsp.o` out, so the library sees no hook (`hook -1`).
#[test]
fn lld_shared_library_weak_reference_activates_a_provide() {
    let Some(case) = have(&["clang", "ar"]).then(ProvideCase::new) else { return };
    case.compile("clang", &[], "main.c", "main.o", MAIN_PRINTS_ONLY);
    case.compile(
        "clang",
        &["-fPIC"],
        "s0.c",
        "s0.o",
        "#include <stdio.h>\nextern int hook(void) __attribute__((weak));\n\
         __attribute__((constructor)) static void c(void) { printf(\"hook %d\\n\", hook ? hook() : -1); }\n",
    );
    command_in("clang", &case.dir).args(["-shared", "s0.o", "-o", "libs0.so", "-Wl,-soname,libs0.so"]).checked_output();
    case.compile(
        "clang",
        &[],
        "bsp.c",
        "bsp.o",
        "#include <stdio.h>\nint board_hook(void) { return 42; }\n\
         __attribute__((constructor)) static void c(void) { puts(\"ctor bsp\"); }\n",
    );
    case.ar("libbsp.a", &["bsp.o"]);
    case.write("defaults.ld", "PROVIDE(hook = board_hook);\n");
    let args = ["main.o", "defaults.ld", "-L.", "-ls0", "-lbsp"];
    assert_eq!(
        case.link_and_run("clang", "ref", true, &args).as_deref(),
        Ok("hook 42\nctor bsp\nmain\n"),
        "LLD 23 links {args:?}"
    );
    assert_eq!(
        case.link_and_run("clang", "bald", true, &args).as_deref(),
        Ok("hook 42\nctor bsp\nmain\n"),
        "libs0.so's weak reference to hook activates the PROVIDE, whose read extracts libbsp.a(bsp.o)"
    );
}

/// GNU ld folds the PROVIDE at its script position: `p2` is referenced and
/// undefined there and `t3` is defined, so the script defines `p2` before
/// `libs0.so` is opened; the library then satisfies no reference and
/// `--as-needed` drops it. GNU ld 2.44 binds `p2` to `t3` and writes no
/// `DT_NEEDED libs0.so` (with the script after the library, or with
/// `--no-as-needed`, it keeps the library).
#[test]
fn gnu_provide_defined_before_an_as_needed_library_leaves_it_unneeded() {
    let Some(case) = have(&["gcc", "readelf"]).then(ProvideCase::new) else { return };
    case.compile("gcc", &[], "main.c", "main.o", MAIN_CALLS_P2);
    case.compile("gcc", &[], "a00.c", "a00.o", "#include <stdio.h>\nvoid t3(void) { puts(\"t3@a00\"); }\n");
    case.compile("gcc", &["-fPIC"], "s0.c", "s0.o", "#include <stdio.h>\nvoid p2(void) { puts(\"p2@s0\"); }\n");
    command_in("gcc", &case.dir).args(["-shared", "s0.o", "-o", "libs0.so", "-Wl,-soname,libs0.so"]).checked_output();
    case.write("defaults.ld", "PROVIDE(p2 = t3);\n");
    let args = ["main.o", "a00.o", "defaults.ld", "-L.", "-Wl,--as-needed", "-ls0", "-Wl,--no-as-needed"];
    let needed = |linker: &str| {
        let run = case.link_and_run("gcc", linker, false, &args);
        let dynamic =
            Command::new("readelf").args(["-dW", &format!("{linker}.out")]).current_dir(&case.dir).checked_output();
        (run, String::from_utf8_lossy(&dynamic.stdout).contains("[libs0.so]"))
    };
    if case.reference_gnu() {
        assert_eq!(needed("ref"), (Ok("main\nt3@a00\n".to_string()), false), "GNU ld 2.44 drops libs0.so");
    }
    assert_eq!(
        needed("bald"),
        (Ok("main\nt3@a00\n".to_string()), false),
        "the PROVIDE defines p2 before libs0.so is opened, so --as-needed must drop libs0.so"
    );
}

/// GNU ld drops the unused `libs0.so` with its references, keeps `libs1.so`
/// for `main.o`'s call of `t1`, and the PROVIDE's read of `t1` is satisfied
/// by that library, so `libbase.a(b.o)` is never extracted: GNU ld 2.44
/// prints `main`, `t1@so` twice (the same without `libs0.so`, or with
/// `--no-as-needed`, where bald agrees).
#[test]
fn gnu_provide_read_after_a_dropped_library_uses_the_retained_library_definition() {
    let Some(case) = have(&["gcc", "ar"]).then(ProvideCase::new) else { return };
    case.compile(
        "gcc",
        &[],
        "main.c",
        "main.o",
        "#include <stdio.h>\nextern void p1(void);\nextern void t1(void);\n\
         int main(void) { puts(\"main\"); p1(); t1(); return 0; }\n",
    );
    case.compile(
        "gcc",
        &["-fPIC"],
        "s0.c",
        "s0.o",
        "extern void t1(void) __attribute__((weak));\nvoid use_s0(void) { if (t1) t1(); }\n",
    );
    case.compile("gcc", &["-fPIC"], "s1.c", "s1.o", "#include <stdio.h>\nvoid t1(void) { puts(\"t1@so\"); }\n");
    for lib in ["s0", "s1"] {
        ok(
            command_in("gcc", &case.dir).args([
                "-shared",
                &format!("{lib}.o"),
                "-o",
                &format!("lib{lib}.so"),
                &format!("-Wl,-soname,lib{lib}.so"),
            ]),
            lib,
        );
    }
    case.compile(
        "gcc",
        &[],
        "b.c",
        "b.o",
        "#include <stdio.h>\nvoid t1(void) { puts(\"t1@ar\"); }\n\
         __attribute__((constructor)) static void c(void) { puts(\"ctor b\"); }\n",
    );
    case.ar("libbase.a", &["b.o"]);
    case.write("defaults.ld", "PROVIDE(p1 = t1);\n");
    let args = ["main.o", "-L.", "-Wl,--as-needed", "-ls0", "defaults.ld", "-ls1", "libbase.a", "-Wl,--no-as-needed"];
    if case.reference_gnu() {
        assert_eq!(case.link_and_run("gcc", "ref", false, &args).as_deref(), Ok("main\nt1@so\nt1@so\n"), "GNU ld 2.44");
    }
    assert_eq!(
        case.link_and_run("gcc", "bald", false, &args).as_deref(),
        Ok("main\nt1@so\nt1@so\n"),
        "libs1.so defines t1 before libbase.a, so the PROVIDE's read must not extract libbase.a(b.o)"
    );
}

/// GNU folds a PROVIDE of `.` in an output-section body before it opens
/// inputs, so the PROVIDE satisfies `main.o`'s `lib_data2` and the
/// `--as-needed` `libs0.so` defines nothing needed. GNU ld 2.44 prints `5`
/// and writes no `DT_NEEDED libs0.so`.
#[test]
fn gnu_in_section_dot_provide_leaves_an_as_needed_library_unneeded() {
    let Some(case) = have(&["gcc", "readelf"]).then(ProvideCase::new) else { return };
    case.compile(
        "gcc",
        &["-fPIE"],
        "main.c",
        "main.o",
        "#include <stdio.h>\nextern int lib_data2;\nint main(void) { printf(\"%d\\n\", lib_data2); return 0; }\n",
    );
    case.compile("gcc", &["-fPIC"], "s0.c", "s0.o", "int lib_data2 = 78;\n");
    command_in("gcc", &case.dir).args(["-shared", "s0.o", "-o", "libs0.so", "-Wl,-soname,libs0.so"]).checked_output();
    case.write("in.ld", "SECTIONS { .data.x : { PROVIDE(lib_data2 = . + 4); LONG(5) LONG(6) } } INSERT AFTER .data;\n");
    let args = ["-pie", "main.o", "-Wl,-T,in.ld", "-L.", "-Wl,--as-needed", "-ls0", "-Wl,--no-as-needed"];
    let needed = |linker: &str| {
        let run = case.link_and_run("gcc", linker, false, &args);
        let dynamic =
            Command::new("readelf").args(["-dW", &format!("{linker}.out")]).current_dir(&case.dir).checked_output();
        (run, String::from_utf8_lossy(&dynamic.stdout).contains("[libs0.so]"))
    };
    if case.reference_gnu() {
        assert_eq!(needed("ref"), (Ok("6\n".to_string()), false), "GNU ld 2.44 drops libs0.so");
    }
    assert_eq!(needed("bald"), (Ok("6\n".to_string()), false), "the in-section PROVIDE satisfies lib_data2");
}
