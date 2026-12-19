//! Batch b50: GNU ld bugzilla PRs whose symbol handling a review found
//! fixed in Bald (757, 5789, 22126, 31067, 33665), and 16710, where Bald
//! follows GNU ld and LLD.

use super::*;

/// PR ld/757: a common in the executable overrode a shared library's
/// 64-byte-aligned `foo`, and the executable's storage kept only the
/// common's alignment, so the library's aligned accesses could fault.
/// Checks that the executable's `foo` is 64-byte aligned, in both input
/// orders and both personalities.
#[test]
fn pr_757_common_overriding_dso_definition_keeps_its_alignment() {
    let Some(t) = x86_64_fixture(&["gcc"]) else { return };
    // GCC folds the library's alignment test to 1: it trusts aligned(64).
    let foo = gcc_with(
        &t,
        &["-fcommon", "-fPIC"],
        "foo.c",
        "int foo __attribute__((aligned(64)));\nint *foo_address (void) { return &foo; }\n",
    );
    let lib = linked(t.path("libfoo.so"), &["-shared"], &[&foo]);
    let main = gcc_with(
        &t,
        &["-fcommon", "-O"],
        "main.c",
        "int foo;\nint *foo_address (void);\n\
         int main (void) { return foo_address () != &foo || ((unsigned long) &foo & 63) != 0; }\n",
    );
    for lld in [false, true] {
        for (name, inputs) in [("first", [&main, &lib]), ("second", [&lib, &main])] {
            let exe = t.path(&format!("{name}-{lld}"));
            let mut link = personality_driver(&t, "gcc", lld);
            link.arg("-Wl,--no-as-needed").args(inputs);
            link.arg(format!("-Wl,-rpath,{}", t.dir.path().display())).arg("-o").arg(&exe);
            link.checked_output();
            let out = Command::new(&exe).output().unwrap();
            assert_eq!(out.status.code(), Some(0), "lld={lld}, main.o {name}: foo is not 64-byte aligned");
        }
    }
}

/// PR ld/5789: a PC-relative reference to an undefined weak hidden `foo`
/// in a shared library linked, and `foo` then read as the load base rather
/// than NULL. Hidden, `foo` can only be 0, which PC-relative code cannot
/// express in a position-independent image.
/// Checks that both personalities refuse the link, also for a static PIE.
#[test]
fn pr_5789_pc_relative_reference_to_hidden_undefined_weak_is_refused() {
    let Some(t) = TestDir::x86_64_quiet() else { return };
    let object = native_asm(
        &t,
        "weak.s",
        ".weak foo\n.hidden foo\n.text\n.globl get\n.type get,@function\nget: lea foo(%rip), %rax\nret\n",
    );
    let lld = || Command::new(personality_linker(&t, true));
    for (what, linker, args) in [
        ("GNU -shared", gnu(), &["-shared"][..]),
        ("LLD -shared", lld(), &["-shared"][..]),
        ("GNU static PIE", gnu(), &["-pie", "--no-dynamic-linker", "-e", "get"][..]),
        ("LLD static PIE", lld(), &["-pie", "--no-dynamic-linker", "-e", "get"][..]),
    ] {
        let stderr = rejected(&link_with(linker, args, &[&object], &t.path("out")));
        assert!(stderr.contains("foo"), "{what}: {stderr}");
    }
}

/// PR ld/16710 asks that `-shared --dynamic-linker` give the library a
/// PT_INTERP. GNU ld (2.44 and master: `.interp` only for executables) and
/// LLD ignore the option there, and tools such as Wild's test harness pass
/// it to every link, so Bald follows them; a library that also runs as a
/// program (libc.so.6) brings its own `.interp` input.
/// Checks that the library gets no interpreter, in both personalities.
#[test]
fn pr_16710_shared_library_ignores_dynamic_linker_as_the_references_do() {
    let Some(t) = TestDir::x86_64_quiet() else { return };
    let object = native_asm(&t, "lib.s", ".text\n.globl f\nf: ret\n");
    for lld in [false, true] {
        let linker = if lld { Command::new(personality_linker(&t, true)) } else { gnu() };
        let lib = t.path(&format!("lib-{lld}.so"));
        assert_success(&link_with(linker, &["-shared", "--dynamic-linker", "/lib/foo.so"], &[&object], &lib));
        let headers = readelf_stdout(&["-lW"], &lib);
        assert!(!headers.contains("INTERP"), "lld={lld}:\n{headers}");
    }
}

/// A library's own `.interp` input still makes its PT_INTERP, as with GNU
/// ld (glibc's libc.so.6 runs as a program this way).
/// Checks the input's interpreter survives `-shared` in both personalities.
#[test]
fn shared_library_keeps_its_own_interp_input() {
    let Some(t) = TestDir::x86_64_quiet() else { return };
    let object = native_asm(
        &t,
        "lib.s",
        ".section .interp,\"a\"\n.asciz \"/lib/own.so\"\n.text\n.globl f\nf: ret\n",
    );
    for lld in [false, true] {
        let linker = if lld { Command::new(personality_linker(&t, true)) } else { gnu() };
        let lib = t.path(&format!("own-{lld}.so"));
        assert_success(&link_with(linker, &["-shared"], &[&object], &lib));
        let headers = readelf_stdout(&["-lW"], &lib);
        assert!(headers.contains("INTERP") && headers.contains("/lib/own.so"), "lld={lld}:\n{headers}");
    }
}

/// A `-T` script that starts SECTIONS at 0 leaves the headers out of every
/// LOAD (wild's `linker-script.c` test, found by the Gentoo corpus test
/// runs). Giving the library the interpreter `--dynamic-linker` named failed
/// the link for want of a PT_PHDR.
/// Checks that GNU mode links it without an interpreter, as GNU ld does.
#[test]
fn shared_library_under_a_script_drops_dynamic_linker_in_gnu_mode() {
    let Some(t) = TestDir::x86_64_quiet() else { return };
    let object = native_asm(&t, "lib.s", ".data\n.globl foo\nfoo: .long 1\n");
    let script = t.write("lib.ld", "SECTIONS { bar : ALIGN(8) { KEEP(*(.data)) } }\n");
    let lib = t.path("lib.so");
    let script = script.to_str().unwrap();
    assert_success(&link_with(
        gnu(),
        &["-shared", "-z", "now", "--dynamic-linker", "/lib/foo.so", "-T", script],
        &[&object],
        &lib,
    ));
    let headers = readelf_stdout(&["-lW"], &lib);
    assert!(!headers.contains("INTERP") && !headers.contains("PHDR"), "{headers}");
}

/// PR ld/22126: with --unresolved-symbols=ignore-all, a dynamically linked
/// non-PIE executable dropped the undefined symbol and called address 0.
/// In a dynamic output the symbol must stay a dynamic import, so the loader
/// binds it or reports it.
/// Checks that it is in .dynsym and the program does not crash.
#[test]
fn pr_22126_ignored_undefined_symbol_stays_a_dynamic_import() {
    let Some(t) = x86_64_fixture(&["gcc"]) else { return };
    let main = gcc_with(
        &t,
        &["-fno-pie"],
        "main.c",
        "extern void this_symbol_might_be_undefined (void);\n\
         int main (void) { this_symbol_might_be_undefined (); return 0; }\n",
    );
    let exe = t.path("main");
    let mut link = driver(&t, "gcc");
    link.args(["-no-pie", "-Wl,--unresolved-symbols=ignore-all"]).arg(&main).arg("-o").arg(&exe);
    link.checked_output();
    let dynsym = readelf_stdout(&["--dyn-syms", "-W"], &exe);
    assert!(dynsym.contains("this_symbol_might_be_undefined"), "{dynsym}");
    let out = Command::new(&exe).output().unwrap();
    assert!(out.status.code().is_some(), "the program crashed: {:?}", out.status);
}

/// PR ld/31067: the `.gnu.warning.SYM` warning fired although
/// --gc-sections removed every reference to SYM.
/// Checks the warning only appears while a reference is live.
#[test]
fn pr_31067_gnu_warning_ignores_references_removed_by_gc() {
    let Some(t) = TestDir::x86_64_quiet() else { return };
    let write = native_asm(
        &t,
        "write.s",
        ".section .text._write,\"ax\",@progbits\n.globl _write\n_write: ret\n\
         .section .gnu.warning._write\n.ascii \"_write is not implemented\"\n",
    );
    let main = native_asm(
        &t,
        "main.s",
        ".section .text._start,\"ax\",@progbits\n.globl _start\n_start: ret\n\
         .section .text.unused,\"ax\",@progbits\n.globl unused\nunused: call _write\nret\n",
    );
    let stderr = no_crash(&ld(&["--gc-sections"], &[&main, &write], &t.path("gc")));
    assert!(!stderr.contains("not implemented"), "warning for a collected reference:\n{stderr}");
    let stderr = no_crash(&ld(&["--gc-sections", "-u", "unused"], &[&main, &write], &t.path("live")));
    assert!(stderr.contains("not implemented"), "no warning for a live reference:\n{stderr}");
}

/// PR ld/33665: one definition `foo` with `.symver foo, foo@@FOO_3.1.0` and
/// `.symver foo, foo@FOO_3.2.0` (GCC's symver attribute), plus a version
/// script naming `foo`, failed with "multiple definition of `foo`".
/// Checks that the library links and exports both versions.
#[test]
fn pr_33665_symver_aliases_of_one_definition_are_not_duplicates() {
    let Some(t) = TestDir::x86_64_quiet() else { return };
    let object = native_asm(
        &t,
        "foo.s",
        ".text\n.globl foo\n.type foo,@function\nfoo: ret\n.size foo, 1\n\
         .symver foo, foo@@FOO_3.1.0\n.symver foo, foo@FOO_3.2.0\n",
    );
    t.write("foo.map", "FOO_3.1.0 { global: foo; local: *; };\nFOO_3.2.0 { } FOO_3.1.0;\n");
    let lib = t.path("libfoo.so");
    let map = format!("--version-script={}", t.path("foo.map").display());
    assert_success(&ld(&["-shared", &map], &[&object], &lib));
    let dynsym = readelf_stdout(&["--dyn-syms", "-W"], &lib);
    assert!(dynsym.contains("foo@@FOO_3.1.0") && dynsym.contains("foo@FOO_3.2.0"), "{dynsym}");
}
