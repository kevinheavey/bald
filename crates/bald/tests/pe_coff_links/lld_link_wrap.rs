//! `/wrap:` (and the MinGW driver's `--wrap`) compared with LLD 23: which
//! body each reference reaches, wrappers from archives and LTO, wrapped
//! imports, alternate names, exports, and the errors for a missing
//! `__real_` symbol.

use crate::support::{cc_for, clang_tools, exit_code};
use bald_test_support_lld::{Flavor, reference_lld, reference_lld_path};
use bald_test_support_pe::pe::{P, bald_as_lld_link, readobj};
use std::path::{Path, PathBuf};
use std::process::{Command, Output};

const X64: &str = "x86_64-pc-windows-msvc";
const CONSOLE: [&str; 4] = ["/nologo", "/nodefaultlib", "/subsystem:console", "/entry:main"];

/// `foo` defined beside its wrapper; `main` reaches it directly and through `bar`.
const WRAPPED: &str = "int foo(void) { return 1; }\n\
    int __real_foo(void);\n\
    int __wrap_foo(void) { return 10 + __real_foo(); }\n\
    int bar(void) { return foo(); }\n\
    int main(void) { return bar() + foo(); }\n";

fn ready() -> bool {
    if !reference_lld_path(Flavor::LldLink).is_file() {
        eprintln!("skipping: no reference lld-link");
        return false;
    }
    clang_tools(&["llvm-lib"])
}

fn compile(t: &P, name: &str, source: &str, flags: &[&str]) -> PathBuf {
    cc_for(t, X64, name, source, &[&["-O0"][..], flags].concat())
}

/// Link with lld-link and bald; each image and the linker's output.
fn link_both(t: &P, stem: &str, args: &[&str], inputs: &[&Path]) -> [(PathBuf, Output); 2] {
    let mut bald = bald_as_lld_link(t.dir.path());
    bald.env("BALD_CACHE", "0");
    [(reference_lld(Flavor::LldLink), "ref"), (bald, "bald")].map(|(mut command, who)| {
        let image = t.path(&format!("{stem}.{who}.exe"));
        let output = command
            .current_dir(t.dir.path())
            .args(CONSOLE)
            .arg(format!("/out:{}", image.display()))
            .args(args)
            .args(inputs)
            .output()
            .unwrap();
        (image, output)
    })
}

/// Both links succeed and, where the host runs PE images, exit with `expected`.
#[track_caller]
fn assert_runs(stem: &str, [(reference, ref_out), (bald, bald_out)]: &[(PathBuf, Output); 2], expected: i32) {
    for (who, output) in [("lld-link", ref_out), ("bald", bald_out)] {
        assert!(output.status.success(), "{stem}: {who}: {}", String::from_utf8_lossy(&output.stderr));
    }
    if let Some(code) = exit_code(reference) {
        assert_eq!(code, expected, "{stem}: lld-link's image");
        assert_eq!(exit_code(bald), Some(expected), "{stem}: bald's image exits as lld-link's does");
    }
}

/// `(name, rva)` of every export.
fn exports(image: &Path) -> Vec<(String, String)> {
    let mut name = String::new();
    let mut rows = Vec::new();
    for line in readobj(&["--coff-exports"], image).lines().map(str::trim) {
        if let Some(value) = line.strip_prefix("Name: ") {
            name = value.to_owned();
        } else if let Some(rva) = line.strip_prefix("RVA: ") {
            rows.push((name.clone(), rva.to_owned()));
        }
    }
    rows
}

/// Every reference to `foo`, even from its own object, reaches the wrapper;
/// `__real_foo` reaches the original; repeating the option changes nothing.
/// An exported `foo` stays the original definition.
#[test]
fn references_reach_the_wrapper_and_real_reaches_the_original() {
    if !ready() {
        return;
    }
    let t = P::new();
    let object = compile(&t, "w.c", WRAPPED, &[]);
    assert_runs("basic", &link_both(&t, "basic", &["/wrap:foo"], &[&object]), 22);
    assert_runs("twice", &link_both(&t, "twice", &["/wrap:foo", "/wrap:foo"], &[&object]), 22);
    let linked = link_both(&t, "export", &["/wrap:foo", "/export:foo", "/export:bar"], &[&object]);
    assert_runs("export", &linked, 22);
    assert_eq!(exports(&linked[1].0), exports(&linked[0].0), "bald exports the bodies lld-link does");
}

/// Without a definition for it, `__real_foo` is undefined, whether or not
/// `foo` is wrapped.
#[test]
fn real_symbols_without_wrapping_are_undefined() {
    if !ready() {
        return;
    }
    let t = P::new();
    let object = compile(&t, "w.c", WRAPPED, &[]);
    for (stem, args) in [("unwrapped", &[][..]), ("other", &["/wrap:nothere"][..])] {
        for (_, output) in link_both(&t, stem, args, &[&object]) {
            assert!(!output.status.success(), "{stem}");
            assert!(String::from_utf8_lossy(&output.stderr).contains("__real_foo"), "{stem}");
        }
    }
}

/// A wrapper in an archive is extracted for a wrapped reference, and only
/// then; it may be bitcode, and so may the references.
#[test]
fn wrappers_come_from_archives_and_lto() {
    if !ready() {
        return;
    }
    let t = P::new();
    let main = compile(
        &t,
        "m.c",
        "int foo(void) { return 1; }\nint bar(void) { return foo(); }\nint main(void) { return bar() + foo(); }\n",
        &[],
    );
    let wrapper_source = "int __real_foo(void);\nint __wrap_foo(void) { return 20 + __real_foo(); }\n";
    let wrapper = compile(&t, "wrap.c", wrapper_source, &[]);
    let archive = t.llvm_lib("wrap.lib", &[&wrapper]);
    assert_runs("archive", &link_both(&t, "archive", &["/wrap:foo"], &[&main, &archive]), 42);
    let bitcode = compile(&t, "wrap-lto.c", wrapper_source, &["-O1", "-flto"]);
    assert_runs("lto wrapper", &link_both(&t, "lto-wrapper", &["/wrap:foo"], &[&main, &bitcode]), 42);
    let unused = compile(&t, "unused.c", "int __wrap_foo(void) { return 20; }\nint marker = 1;\n", &[]);
    let unused = t.llvm_lib("unused.lib", &[&unused]);
    let alone = compile(&t, "alone.c", "int main(void) { return 5; }\n", &[]);
    let linked = link_both(&t, "unreferenced", &["/wrap:foo"], &[&alone, &unused]);
    assert_runs("unreferenced", &linked, 5);
    // The wrapper's member, and so its `.data`, stays in the archive.
    for (image, _) in &linked {
        assert!(!readobj(&["--sections"], image).contains("Name: .data"), "{}", image.display());
    }
}

/// A wrapped `__declspec(dllimport)` reference and a wrapped alternate name
/// reach the wrapper, which reaches the import or the default.
#[test]
fn imports_and_alternate_names_are_wrapped() {
    if !ready() {
        return;
    }
    let t = P::new();
    let object = compile(
        &t,
        "alt.c",
        "#pragma comment(linker, \"/alternatename:foo=foo_default\")\n\
         int foo_default(void) { return 7; }\n\
         int foo(void);\n\
         int __real_foo(void);\n\
         int __wrap_foo(void) { return 30 + __real_foo(); }\n\
         int main(void) { return foo(); }\n",
        &[],
    );
    assert_runs("alternatename", &link_both(&t, "alt", &["/wrap:foo"], &[&object]), 37);
    let Some(library) = t.import_lib("e", &["ext"]) else {
        eprintln!("skipping the import case: llvm-dlltool missing");
        return;
    };
    let object = compile(
        &t,
        "import.c",
        "__declspec(dllimport) int ext(void);\n\
         int __real_ext(void);\n\
         int __wrap_ext(void) { return 3 + __real_ext(); }\n\
         int main(void) { return ext(); }\n",
        &[],
    );
    let linked = link_both(&t, "import", &["/wrap:ext"], &[&object, &library]);
    for (who, output) in [("lld-link", &linked[0].1), ("bald", &linked[1].1)] {
        assert!(output.status.success(), "{who}: {}", String::from_utf8_lossy(&output.stderr));
    }
    let imports = |image: &Path| readobj(&["--coff-imports"], image).lines().filter(|l| l.contains("Symbol:")).count();
    assert_eq!(imports(&linked[1].0), imports(&linked[0].0), "bald imports what lld-link does");
}

/// The MinGW driver's `--wrap` wraps as lld-link's `/wrap:` does.
#[test]
fn mingw_wrap_matches_ld_lld() {
    if !ready() {
        return;
    }
    let ld_lld = reference_lld_path(Flavor::LdLld);
    if !ld_lld.is_file() {
        eprintln!("skipping: no reference ld.lld");
        return;
    }
    let t = P::new();
    let object = cc_for(
        &t,
        "x86_64-w64-mingw32",
        "g.c",
        "int foo(void) { return 1; }\nint __real_foo(void);\n\
         int __wrap_foo(void) { return 40 + __real_foo(); }\nint start(void) { return foo(); }\n",
        &["-O0"],
    );
    let bald = bald_test_support_base::bald_as(t.dir.path(), "ld.lld");
    let images = [(ld_lld, "ref"), (bald, "bald")].map(|(linker, who)| {
        let image = t.path(&format!("g.{who}.exe"));
        let output = Command::new(linker)
            .args(["-m", "i386pep", "-e", "start", "--subsystem=console", "--wrap=foo", "-o"])
            .arg(&image)
            .arg(&object)
            .env("BALD_CACHE", "0")
            .output()
            .unwrap();
        assert!(output.status.success(), "{who}: {}", String::from_utf8_lossy(&output.stderr));
        image
    });
    if let Some(code) = exit_code(&images[0]) {
        assert_eq!(code, 41);
        assert_eq!(exit_code(&images[1]), Some(41));
    }
}
