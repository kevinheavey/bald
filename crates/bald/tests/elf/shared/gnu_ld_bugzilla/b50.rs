//! Batch b50: GNU ld bugzilla PRs whose symbol handling a review found
//! fixed in Bald (757, 5789, 22126, 31067, 33665) or still open (16710).

use super::*;

/// PR ld/757: a common in the executable overrode a shared library's
/// 64-byte-aligned `foo`, and the executable's storage kept only the
/// common's alignment, so the library's aligned accesses could fault.
/// Checks that the executable's `foo` is 64-byte aligned, in both input
/// orders and both personalities.
#[test]
#[ignore = "Bald has this bug (GNU ld PR 757): LLD mode: a common overriding an aligned DSO definition keeps only its own alignment"]
fn pr_757_common_overriding_dso_definition_keeps_its_alignment() {
    if !elf_x86_64_host() || !have(&["gcc"]) {
        return;
    }
    let t = TestDir::new();
    // GCC folds the library's alignment test to 1: it trusts aligned(64).
    let foo = cc(
        &t,
        "gcc",
        &["-fcommon", "-fPIC"],
        "foo.c",
        "int foo __attribute__((aligned(64)));\nint *foo_address (void) { return &foo; }\n",
    );
    let lib = t.path("libfoo.so");
    assert_success(&ld(&["-shared"], &[&foo], &lib));
    let main = cc(
        &t,
        "gcc",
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
            assert_success(&link.output().unwrap());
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
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let object = gas(
        &t,
        "as",
        &[],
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

/// PR ld/16710: `-shared --dynamic-linker` was silently ignored, so a
/// library meant to be runnable (like libc.so) got no PT_INTERP.
/// Checks that the library gets the requested interpreter, in both
/// personalities.
#[test]
#[ignore = "Bald has this bug (GNU ld PR 16710): -shared ignores --dynamic-linker; fixed in GNU master, but the GNU ld 2.44 reference and lld also ignore it"]
fn pr_16710_shared_library_honours_dynamic_linker() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let object = gas(&t, "as", &[], "lib.s", ".text\n.globl f\nf: ret\n");
    for lld in [false, true] {
        let linker = if lld { Command::new(personality_linker(&t, true)) } else { gnu() };
        let lib = t.path(&format!("lib-{lld}.so"));
        assert_success(&link_with(linker, &["-shared", "--dynamic-linker", "/lib/foo.so"], &[&object], &lib));
        let headers = readelf_stdout(&["-lW"], &lib);
        assert!(headers.contains("INTERP") && headers.contains("/lib/foo.so"), "lld={lld}:\n{headers}");
    }
}

/// PR ld/22126: with --unresolved-symbols=ignore-all, a dynamically linked
/// non-PIE executable dropped the undefined symbol and called address 0.
/// In a dynamic output the symbol must stay a dynamic import, so the loader
/// binds it or reports it.
/// Checks that it is in .dynsym and the program does not crash.
#[test]
#[ignore = "Bald has this bug (GNU ld PR 22126): an ignored undefined symbol is dropped from a dynamic executable, which then calls address 0"]
fn pr_22126_ignored_undefined_symbol_stays_a_dynamic_import() {
    if !elf_x86_64_host() || !have(&["gcc"]) {
        return;
    }
    let t = TestDir::new();
    let main = cc(
        &t,
        "gcc",
        &["-fno-pie"],
        "main.c",
        "extern void this_symbol_might_be_undefined (void);\n\
         int main (void) { this_symbol_might_be_undefined (); return 0; }\n",
    );
    let exe = t.path("main");
    let mut link = driver(&t, "gcc");
    link.args(["-no-pie", "-Wl,--unresolved-symbols=ignore-all"]).arg(&main).arg("-o").arg(&exe);
    assert_success(&link.output().unwrap());
    let dynsym = readelf_stdout(&["--dyn-syms", "-W"], &exe);
    assert!(dynsym.contains("this_symbol_might_be_undefined"), "{dynsym}");
    let out = Command::new(&exe).output().unwrap();
    assert!(out.status.code().is_some(), "the program crashed: {:?}", out.status);
}

/// PR ld/31067: the `.gnu.warning.SYM` warning fired although
/// --gc-sections removed every reference to SYM.
/// Checks the warning only appears while a reference is live.
#[test]
#[ignore = "Bald has this bug (GNU ld PR 31067): .gnu.warning fires for a reference only a collected section made"]
fn pr_31067_gnu_warning_ignores_references_removed_by_gc() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let write = gas(
        &t,
        "as",
        &[],
        "write.s",
        ".section .text._write,\"ax\",@progbits\n.globl _write\n_write: ret\n\
         .section .gnu.warning._write\n.ascii \"_write is not implemented\"\n",
    );
    let main = gas(
        &t,
        "as",
        &[],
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
#[ignore = "Bald has this bug (GNU ld PR 33665): GNU mode reports foo and its own foo@@V alias as multiple definitions"]
fn pr_33665_symver_aliases_of_one_definition_are_not_duplicates() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let object = gas(
        &t,
        "as",
        &[],
        "foo.s",
        ".text\n.globl foo\n.type foo,@function\nfoo: ret\n.size foo, 1\n\
         .symver foo, foo@@FOO_3.1.0\n.symver foo, foo@FOO_3.2.0\n",
    );
    write(&t, "foo.map", "FOO_3.1.0 { global: foo; local: *; };\nFOO_3.2.0 { } FOO_3.1.0;\n");
    let lib = t.path("libfoo.so");
    let map = format!("--version-script={}", t.path("foo.map").display());
    assert_success(&ld(&["-shared", &map], &[&object], &lib));
    let dynsym = readelf_stdout(&["--dyn-syms", "-W"], &lib);
    assert!(dynsym.contains("foo@@FOO_3.1.0") && dynsym.contains("foo@FOO_3.2.0"), "{dynsym}");
}
