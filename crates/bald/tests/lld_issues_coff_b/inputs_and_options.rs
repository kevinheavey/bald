//! Input discovery, archives and driver options.

use crate::{available, console, entry_and_helper, ld_lld, lld_link, ok, s, stderr, tool, with};
use bald_test_support_pe::pe::{P, pe_has_section};

/// LLD #55948: lld-link on a non-Windows host takes `/libpath:\dir\sub` literally instead of
/// treating the backslashes as separators, as link.exe-style command lines expect, and so cannot
/// find libraries in that directory.
#[test]
#[ignore = "Deliberate choice (LLD #55948): backslash-separated /libpath: directories are not found on Unix hosts"]
fn lld_55948_backslash_libpath_finds_library() {
    if !available(&["llvm-lib"]) {
        return;
    }
    let t = P::new();
    let (entry, helper) = entry_and_helper(&t);
    let dir = t.path("libs/sub");
    std::fs::create_dir_all(&dir).unwrap();
    tool("llvm-lib", &[&format!("/out:{}", s(&dir.join("helper.lib"))), s(&helper)]);
    let backslashed = s(&dir).replace('/', "\\");
    let libpath = format!("/libpath:{backslashed}");
    let flags = console("p.exe");
    ok(&lld_link(&t, &with(&flags, &[s(&entry), &libpath, "helper.lib"])));
}

/// LLD #56906: a `.res` member of an archive given to `/wholearchive:` is rejected as an
/// unknown file type; link.exe loads it as a resource like a `.res` on the command line.
#[test]
#[ignore = "Bald has this bug (LLD #56906): rejects .res archive members under /wholearchive"]
fn lld_56906_wholearchive_res_member_becomes_resource() {
    if !available(&["llvm-rc", "llvm-ar"]) {
        return;
    }
    let t = P::new();
    let (entry, helper) = entry_and_helper(&t);
    let rc = t.path("r.rc");
    std::fs::write(&rc, "1 RCDATA { \"hello\" }\n").unwrap();
    let res = t.path("r.res");
    tool("llvm-rc", &["/fo", s(&res), s(&rc)]);
    let archive = t.path("lib.a");
    tool("llvm-ar", &["rcs", s(&archive), s(&res), s(&helper)]);
    let flags = console("r.exe");
    ok(&lld_link(&t, &with(&flags, &[s(&entry), &format!("/wholearchive:{}", s(&archive))])));
    assert!(pe_has_section(&t.path("r.exe"), b".rsrc"));
}

/// LLD #58445: `/WINMD:NO` (passed by MSBuild) is not recognised and is treated as an input
/// file; link.exe accepts it, and `NO` means no metadata file is wanted.
#[test]
#[ignore = "Bald has this bug (LLD #58445): /winmd:no is rejected as an unknown option"]
fn lld_58445_winmd_no_is_accepted() {
    if !available(&[]) {
        return;
    }
    let t = P::new();
    let (entry, helper) = entry_and_helper(&t);
    let flags = console("w.exe");
    ok(&lld_link(&t, &with(&flags, &[s(&entry), s(&helper), "/WINMD:NO"])));
}

/// LLD #60623: a duplicate-symbol error between two i386 MinGW objects is preceded by spurious
/// "failed to compute relocation: IMAGE_REL_I386_REL32" warnings for each file.
#[test]
fn lld_60623_i386_duplicate_symbol_has_no_relocation_warnings() {
    // GCC's objects (with DWARF `.eh_frame` relocations) trigger the warnings; clang's do not.
    if !available(&["i686-w64-mingw32-gcc"]) {
        return;
    }
    let t = P::new();
    let source = t.path("a.c");
    std::fs::write(&source, "int main() { return 0; }\n").unwrap();
    let a = t.path("a.obj");
    tool("i686-w64-mingw32-gcc", &["-c", s(&source), "-o", s(&a)]);
    let b = t.path("b.obj");
    std::fs::copy(&a, &b).unwrap();
    let output = ld_lld(&t, &["-m", "i386pe", "-o", "d.exe", s(&a), s(&b)]);
    assert!(!output.status.success());
    let error = stderr(&output);
    assert!(error.contains("_main"), "{error}");
    assert!(!error.contains("failed to compute relocation"), "{error}");
}

/// LLD #126954: `/defaultlib:HELPER` does not find `helper.lib` on a case-sensitive file
/// system, though MSVC objects name `OLDNAMES`/`LIBCMT` in upper case while the SDK ships
/// lower-case file names; library search should be case-insensitive for compatibility.
#[test]
#[ignore = "Deliberate choice (LLD #126954): library search is case-sensitive on Unix hosts"]
fn lld_126954_defaultlib_search_ignores_case() {
    if !available(&["llvm-lib"]) {
        return;
    }
    let t = P::new();
    let (entry, helper) = entry_and_helper(&t);
    let dir = t.path("libs");
    std::fs::create_dir_all(&dir).unwrap();
    tool("llvm-lib", &[&format!("/out:{}", s(&dir.join("helper.lib"))), s(&helper)]);
    let libpath = format!("/libpath:{}", s(&dir));
    let flags = ["/entry:entry".to_owned(), "/subsystem:console".into(), "/out:c.exe".into(), libpath];
    ok(&lld_link(&t, &with(&flags, &[s(&entry), "/defaultlib:HELPER"])));
}

/// LLD #133044: with a library listed before the objects (`ttt.lib hello.obj ttt.obj`), the
/// reference from hello.obj pulls the member out of the library before ttt.obj is read, giving a
/// duplicate symbol; link.exe resolves against the explicit objects first and links.
#[test]
#[ignore = "Bald has this bug (LLD #133044): a library listed before an object that defines the same symbol gives a duplicate"]
fn lld_133044_library_before_defining_object_links() {
    if !available(&["llvm-lib"]) {
        return;
    }
    let t = P::new();
    let (entry, helper) = entry_and_helper(&t);
    let library = t.llvm_lib("helper.lib", &[&helper]);
    let flags = console("dup.exe");
    ok(&lld_link(&t, &with(&flags, &[s(&library), s(&entry), s(&helper)])));
}

/// LLD #185312: the MinGW front end (`-m i386pe`/`i386pep`) rejects `-T script` as an unknown
/// argument; GNU ld accepts linker scripts for PE targets.
#[test]
#[ignore = "Deliberate choice (LLD #185312): -T is an unknown argument in the MinGW front end"]
fn lld_185312_mingw_accepts_linker_script_option() {
    if !available(&[]) {
        return;
    }
    let t = P::new();
    let object = t.assemble("p", "x86_64-w64-mingw32", ".text\n.globl entry\nentry: ret\n");
    let script = t.path("s.ld");
    std::fs::write(&script, "SECTIONS\n{\n  .text : { *(.text) }\n}\n").unwrap();
    let output = ld_lld(&t, &["-m", "i386pep", "-T", s(&script), "-e", "entry", "-o", "p.exe", s(&object)]);
    let error = stderr(&output);
    assert!(!error.contains("unknown argument"), "{error}");
}
