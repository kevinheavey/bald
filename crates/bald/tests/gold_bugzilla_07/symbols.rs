//! Symbol resolution and export: version scripts, `--as-needed`,
//! `--dynamic-list`, and the LTO plugin.

use super::*;

/// Gold PR 16100: a replacement `operator delete(void*)` that a version
/// script makes local stayed exported (`T _ZdlPv`) when another shared
/// library on the command line referenced it. It must be local.
#[test]
fn pr_16100_version_script_local_despite_shlib_reference() {
    let Some(f) = Fixture::native(&["g++"]) else { return };
    let lib1 = f.write("lib1.cc", "void test1(char * p) { delete p; }\n");
    f.driver_link_ok("g++", &["-shared", "-fPIC", "-fno-sized-deallocation", "-o", "lib1.so", lib1.to_str().unwrap()]);
    let dynsyms = f.readelf(&["--dyn-syms"], "lib1.so");
    assert!(dynsyms.contains(" _ZdlPv@"), "lib1.so must reference _ZdlPv:\n{dynsyms}");
    f.cc("g++", "lib2.cc", "void operator delete(void *) throw() {}\nextern \"C\" void test2() {}\n", &["-fPIC"]);
    f.write("lib2.ver", "{\nglobal:\n  test2;\nlocal:\n  *;\n};\n");
    f.driver_link_ok("g++", &["-shared", "-o", "lib2.so", "-Wl,--version-script,lib2.ver", "lib2.o", "-L.", "-l1"]);
    let syms = f.nm(&[], "lib2.so");
    assert!(syms.lines().any(|line| line.ends_with(" t _ZdlPv")), "{syms}");
    let dynsyms = f.readelf(&["--dyn-syms"], "lib2.so");
    assert!(!dynsyms.contains("_ZdlPv"), "{dynsyms}");
}

/// Gold PR 16979: a reference to `malloc` resolved by an unversioned
/// definition in `libmalloc.so` was overridden by the versioned one in
/// libc seen later, so with `--as-needed` `libmalloc.so` was dropped and
/// the system malloc used. The program must use `libmalloc.so`'s malloc.
#[test]
fn pr_16979_shlib_definition_not_overridden_by_later_versioned_one() {
    let Some(f) = Fixture::native(&["gcc"]) else { return };
    f.gcc_pic("libmalloc.c", "#include <stdlib.h>\nvoid* malloc(size_t length) { return NULL; }\n");
    f.driver_link_ok("gcc", &["-shared", "libmalloc.o", "-o", "libmalloc.so"]);
    let main = "#include <stdlib.h>\nint main() { void *x = malloc(5); return x == NULL ? 0 : 1; }\n";
    f.gcc_pic("main.c", main);
    f.driver_link_ok("gcc", &["-Wl,--as-needed", "-o", "main", "main.o", "libmalloc.so"]);
    let dynamic = f.readelf(&["-d"], "main");
    assert!(dynamic.contains("Shared library: [libmalloc.so]"), "{dynamic}");
    assert_eq!(f.exec("main").status.code(), Some(0), "the system malloc was used");
}

/// Gold PR 17406: with `--as-needed -lpcre x.o`, gold treated the library
/// as needed because of a reference that only appears later on the
/// command line. Per the ld manual (and GNU ld), a library is needed only
/// if it satisfies a reference seen *at that point*, so the later
/// reference must be undefined. ld.lld, whose rules Bald follows under the
/// gold name, resolves against every library and keeps this one needed.
#[test]
fn pr_17406_as_needed_ignores_later_references() {
    let Some(f) = Fixture::native(&["gcc"]) else { return };
    f.gcc_pic("p.c", "int p_fn(void) { return 3; }\n");
    f.driver_link_ok("gcc", &["-shared", "p.o", "-o", "libp.so"]);
    f.gcc("x.c", "int p_fn(void);\nint main(void) { return p_fn(); }\n", &[]);
    let args = ["--as-needed", "-L.", "-lp", "x.o", "-e", "main", "-o", "x"];
    let text = rejected(&f.bfd(&args), "--as-needed");
    assert!(text.contains("x.o: in function `main':") && text.contains("undefined reference to `p_fn'"), "{text}");
    let warned = [&["--warn-unresolved-symbols", "--fatal-warnings"][..], &args].concat();
    assert!(rejected(&f.bfd(&warned), "--fatal-warnings").contains("warning: undefined reference to `p_fn'"));
    f.gold_ok(&args);
    assert!(f.readelf(&["-d"], "x").contains("libp.so"));
}

/// Gold PR 17448: `--dynamic-list=<(echo '{ main; };')` (a non-seekable
/// pipe) failed to parse in gold ("unexpected $end"). Like GNU ld, a list
/// read from a pipe must work and export `main`.
#[test]
fn pr_17448_dynamic_list_from_pipe() {
    let Some(f) = Fixture::native(&["gcc"]) else { return };
    f.gcc("main.c", "#include <stdio.h>\nint main(void) { puts(\"hi\"); return 0; }\n", &[]);
    let mut child = f
        .driver("gcc")
        .args(["-Wl,--dynamic-list=/dev/stdin", "main.o", "-o", "main"])
        .stdin(std::process::Stdio::piped())
        .stderr(std::process::Stdio::piped())
        .spawn()
        .unwrap();
    std::io::Write::write_all(&mut child.stdin.take().unwrap(), b"{ main; };\n").unwrap();
    let out = child.wait_with_output().unwrap();
    assert!(out.status.success(), "{}", stderr(&out));
    let dynsyms = f.readelf(&["--dyn-syms"], "main");
    assert!(dynsyms.lines().any(|line| line.contains(" FUNC ") && line.ends_with(" main")), "{dynsyms}");
}

/// Gold PR 16544: with `-plugin` and an (empty) archive as the only input,
/// gold had no ELF object to fix the target and hit an internal error in
/// `parameters.h`. The link must fail with an ordinary diagnostic.
#[test]
fn pr_16544_plugin_with_only_an_archive_input() {
    let Some(f) = Fixture::native(&["gcc"]) else { return };
    let plugin = f.stdout("gcc", &["-print-prog-name=liblto_plugin.so"]).trim().to_owned();
    bald_test_support_host_tools::skip_unless!(plugin.starts_with('/'), "skipping: no liblto_plugin.so");
    f.write("ar_file", "!<arch>\n");
    rejected(&f.gold(&["-plugin", &plugin, "-o", "output", "ar_file"]), "plugin with an empty archive");
}
