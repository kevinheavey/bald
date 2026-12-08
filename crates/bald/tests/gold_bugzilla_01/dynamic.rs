//! Shared objects: version scripts, version definitions, shlib undefined
//! symbols, `-u` and `-z origin`.

use super::*;

const LIB: &str = "int foo(void) { return 1; }\nint bar = 2;\n";

/// Gold PR 6388: a version script `TEST_SYMBOL { global: *; };` used to add
/// a version to every symbol of a shared library caused an internal error
/// in `do_define_in_output_data`. The link must succeed and export the
/// symbols as `@@TEST_SYMBOL`.
#[test]
fn pr_6388_global_star_version_script() {
    let Some(f) = Fixture::native(&["gcc"]) else { return };
    f.cc("gcc", "lib.c", LIB, &["-fPIC"]);
    f.write("version.ld", "TEST_SYMBOL { global: *; };\n");
    f.gold_ok(&["-shared", "--version-script", "version.ld", "lib.o", "-o", "test.so"]);
    let dynsyms = f.readelf(&["--dyn-syms"], "test.so");
    for name in ["foo@@TEST_SYMBOL", "bar@@TEST_SYMBOL"] {
        assert!(dynsyms.contains(name), "missing {name}:\n{dynsyms}");
    }
}

/// Gold PR 6501: gold named the base version definition after the output
/// file instead of its soname, so the kernel's two vDSOs (same soname,
/// different file names) got different layouts. With `-soname`, the BASE
/// verdef must carry the soname.
#[test]
fn pr_6501_base_version_uses_soname() {
    let Some(f) = Fixture::native(&["gcc"]) else { return };
    f.cc("gcc", "lib.c", LIB, &["-fPIC"]);
    f.write("v.ld", "VER_1 { global: foo; local: *; };\n");
    for out in ["vdso-int80.so", "vdso-sysenter.so"] {
        f.gold_ok(&["-shared", "-soname", "linux-gate.so.1", "--version-script", "v.ld", "lib.o", "-o", out]);
        let versions = f.readelf(&["-V"], out);
        let base = versions.lines().find(|line| line.contains("Flags: BASE")).unwrap_or_else(|| panic!("{versions}"));
        assert!(base.ends_with("Name: linux-gate.so.1"), "{out}: {base}");
    }
}

/// Gold PR 6858: unlike GNU ld, gold did not imply `--allow-shlib-undefined`
/// for `-shared`, so a shared library linked against another one with
/// unresolved references failed. `-shared` must allow them (and
/// `--no-allow-shlib-undefined` must still report them).
#[test]
fn pr_6858_shared_allows_shlib_undefined() {
    let Some(f) = Fixture::native(&["gcc"]) else { return };
    f.cc("gcc", "dep.c", "extern int missing(void);\nint dep(void) { return missing(); }\n", &["-fPIC"]);
    f.cc("gcc", "top.c", "extern int dep(void);\nint top(void) { return dep(); }\n", &["-fPIC"]);
    f.gold_ok(&["-shared", "dep.o", "-o", "libdep.so"]);
    f.gold_ok(&["-shared", "top.o", "-L.", "-ldep", "-o", "libtop.so"]);
    let text = rejected(
        &f.gold(&["-shared", "--no-allow-shlib-undefined", "top.o", "-L.", "-ldep", "-o", "strict.so"]),
        "--no-allow-shlib-undefined",
    );
    assert!(text.contains("missing"), "{text}");
}

/// Gold PR 6859: a `-u SYMBOL` that no input defines was added to `.dynsym`
/// as well as `.symtab`. GNU ld leaves it out of the dynamic symbol table.
#[test]
fn pr_6859_undefined_option_symbol_not_in_dynsym() {
    let Some(f) = Fixture::native(&["gcc"]) else { return };
    f.cc("gcc", "lib.c", LIB, &["-fPIC"]);
    f.gold_ok(&["-shared", "-u", "undef_sym", "lib.o", "-o", "u.so"]);
    let dynsyms = f.readelf(&["--dyn-syms"], "u.so");
    assert!(!dynsyms.contains("undef_sym"), "-u symbol exported:\n{dynsyms}");
    assert!(dynsyms.contains(" foo"), "{dynsyms}");
}

/// Gold PR 10291: gold rejected `-z origin`, breaking builds that pass it
/// with a `$ORIGIN` rpath. It must be accepted and set DF_ORIGIN and
/// DF_1_ORIGIN, as GNU ld does.
#[test]
fn pr_10291_z_origin_sets_flags() {
    let Some(f) = Fixture::native(&["gcc"]) else { return };
    f.cc("gcc", "lib.c", LIB, &["-fPIC"]);
    f.gold_ok(&["-shared", "-z", "origin", "-rpath", "$ORIGIN/../lib", "-o", "zo.so", "lib.o"]);
    let dynamic = f.readelf(&["-d"], "zo.so");
    let flags =
        dynamic.lines().find(|line| line.contains("(FLAGS)")).unwrap_or_else(|| panic!("no DT_FLAGS:\n{dynamic}"));
    assert!(flags.contains("ORIGIN"), "{flags}");
    let flags_1 =
        dynamic.lines().find(|line| line.contains("(FLAGS_1)")).unwrap_or_else(|| panic!("no DT_FLAGS_1:\n{dynamic}"));
    assert!(flags_1.contains("ORIGIN"), "{flags_1}");
    assert!(dynamic.contains("$ORIGIN/../lib"), "{dynamic}");
}
