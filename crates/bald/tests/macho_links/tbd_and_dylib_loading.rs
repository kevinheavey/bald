#![cfg(any(target_os = "linux", windows))]
use std::path::{Path, PathBuf};
use std::process::{Command, Output};

use bald_test_support_base::bald_executable;
use bald_test_support_lld::{Flavor, reference_lld_path};
use bald_test_support_macho::image::dylib_commands;
use bald_test_support_macho::macho::{Md, assert_success, objdump};

const LIBSYSTEM: &str = concat!(
    "--- !tapi-tbd\ntbd-version: 4\ntargets: [ arm64-macos ]\n",
    "install-name: '/usr/lib/libSystem.B.dylib'\ncurrent-version: 1311\nexports:\n",
    "  - targets: [ arm64-macos ]\n    symbols: [ dyld_stub_binder, __tlv_bootstrap ]\n...\n",
);

/// A v4 stub document (no `...` terminator): `install`, the re-exported
/// install names and the exported symbols.
fn document(install: &str, reexports: &[&str], symbols: &[&str]) -> String {
    let mut text = format!("--- !tapi-tbd\ntbd-version: 4\ntargets: [ arm64-macos ]\ninstall-name: '{install}'\n");
    if !reexports.is_empty() {
        let list = reexports.iter().map(|name| format!("'{name}'")).collect::<Vec<_>>().join(", ");
        text += &format!("reexported-libraries:\n  - targets: [ arm64-macos ]\n    libraries: [ {list} ]\n");
    }
    let list = symbols.iter().map(|name| format!("'{name}'")).collect::<Vec<_>>().join(", ");
    text + &format!("exports:\n  - targets: [ arm64-macos ]\n    symbols: [ {list} ]\n")
}

/// Write `text` at `relative` under the test directory.
fn write(t: &Md, relative: &str, text: &str) -> PathBuf {
    let path = t.path(relative);
    std::fs::create_dir_all(path.parent().unwrap()).unwrap();
    std::fs::write(&path, text).unwrap();
    path
}

/// A stand-in SDK with only libSystem.
fn sdk(t: &Md) -> PathBuf {
    write(t, "sdk/usr/lib/libSystem.tbd", LIBSYSTEM);
    t.path("sdk")
}

/// An object whose `_main` calls each of `calls`.
fn caller(t: &Md, name: &str, calls: &[&str]) -> PathBuf {
    let body: String = calls.iter().map(|symbol| format!("  bl {symbol}\n")).collect();
    t.compile(
        &["clang", "-target", "arm64-apple-macos11"],
        &format!("{name}.s"),
        &format!(".globl _main\n.p2align 2\n_main:\n{body}  ret\n"),
        &[],
    )
}

fn link(program: &Path, root: &Path, out: &Path, args: &[&str]) -> Output {
    Command::new(program)
        .env("BALD_CACHE", "0")
        .args(["-arch", "arm64", "-platform_version", "macos", "11.0", "13.0", "-no_fixup_chains", "-syslibroot"])
        .arg(root)
        .arg("-o")
        .arg(out)
        .args(args)
        .arg("-lSystem")
        .output()
        .unwrap()
}

fn link_both(t: &Md, root: &Path, args: &[&str]) -> ((PathBuf, Output), (PathBuf, Output)) {
    let reference = t.path("ref.out");
    let reference_output = link(&reference_lld_path(Flavor::Ld64Lld), root, &reference, args);
    let ours = t.path("bald.out");
    let our_output = link(&bald_executable(), root, &ours, args);
    ((reference, reference_output), (ours, our_output))
}

/// The install names of the image's LC_LOAD_DYLIB / LC_LOAD_WEAK_DYLIB commands.
fn loaded(image: &Path) -> Vec<String> {
    let data = std::fs::read(image).unwrap();
    let mut names: Vec<String> =
        dylib_commands(&data).into_iter().filter(|c| c.cmd != 0xd).map(|command| command.name).collect();
    names.sort();
    names
}

/// `(dylib, symbol)` of each classic bind and lazy bind of the image.
fn binds(image: &Path) -> Vec<(String, String)> {
    let mut rows: Vec<(String, String)> = objdump(&["--macho", "--bind", "--lazy-bind"], image)
        .lines()
        .filter(|line| line.starts_with("__"))
        .map(|line| {
            let words: Vec<&str> = line.split_whitespace().filter(|word| *word != "(weak_import)").collect();
            (words[words.len() - 2].to_owned(), words[words.len() - 1].to_owned())
        })
        .filter(|(_, symbol)| symbol != "dyld_stub_binder")
        .collect();
    rows.sort();
    rows
}

fn pairs(rows: &[(&str, &str)]) -> Vec<(String, String)> {
    let mut rows: Vec<(String, String)> = rows.iter().map(|(a, b)| (a.to_string(), b.to_string())).collect();
    rows.sort();
    rows
}

/// ld64.lld 23 treats every library a stub inlines the same way, whichever stub
/// it is in: `findDylib` builds a `DylibFile` for a re-exported install name
/// from the documents of the top-level stub being read, and one at a public
/// location (`/usr/lib/<name>`) is linked implicitly with its own
/// LC_LOAD_DYLIB. Here `libA.tbd` (explicit) re-exports `/opt/libB.dylib`,
/// found as `<sdk>/opt/libB.tbd`, which re-exports `/usr/lib/libC.dylib` from
/// one of its own inlined documents.
#[test]
fn reexported_stub_public_inlined_library_is_linked_implicitly() {
    let Some(t) = Md::with_tools() else { return };
    let root = sdk(&t);
    let a = write(&t, "libA.tbd", &(document("/opt/libA.dylib", &["/opt/libB.dylib"], &["_a"]) + "...\n"));
    write(
        &t,
        "sdk/opt/libB.tbd",
        &(document("/opt/libB.dylib", &["/usr/lib/libC.dylib"], &["_b"])
            + &document("/usr/lib/libC.dylib", &[], &["_c"])
            + "...\n"),
    );
    let main = caller(&t, "main", &["_a", "_b", "_c"]);
    let args = [main.to_str().unwrap(), a.to_str().unwrap()];
    let ((reference, reference_output), (ours, our_output)) = link_both(&t, &root, &args);
    assert_success(&reference_output, "ld64.lld");
    let expected = pairs(&[("libA", "_a"), ("libA", "_b"), ("libC", "_c")]);
    assert_eq!(binds(&reference), expected, "reference binds");
    assert!(loaded(&reference).contains(&"/usr/lib/libC.dylib".to_owned()));
    assert_success(&our_output, "bald");
    assert_eq!(
        (binds(&ours), loaded(&ours)),
        (expected, loaded(&reference)),
        "ld64.lld 23 links a public library inlined in a re-exported stub directly"
    );
}

/// A library a stub inlines but that nothing re-exports exports nothing to
/// clients: ld64.lld 23 only builds a `DylibFile` for an inlined document when an
/// install name it looks up names it. `libB.tbd` (re-exported by the explicit
/// `libA.tbd`) inlines `/opt/libD.dylib` without re-exporting it, so a reference
/// to its `_d` is undefined for ld64.lld.
#[test]
fn reexported_stub_unreachable_inlined_library_exports_nothing() {
    let Some(t) = Md::with_tools() else { return };
    let root = sdk(&t);
    let a = write(&t, "libA.tbd", &(document("/opt/libA.dylib", &["/opt/libB.dylib"], &["_a"]) + "...\n"));
    write(
        &t,
        "sdk/opt/libB.tbd",
        &(document("/opt/libB.dylib", &[], &["_b"]) + &document("/opt/libD.dylib", &[], &["_d"]) + "...\n"),
    );
    let main = caller(&t, "main", &["_d"]);
    let args = [main.to_str().unwrap(), a.to_str().unwrap()];
    let ((_, reference_output), (ours, our_output)) = link_both(&t, &root, &args);
    let reference_error = String::from_utf8_lossy(&reference_output.stderr);
    assert!(
        !reference_output.status.success() && reference_error.contains("undefined symbol: _d"),
        "reference: {reference_error}"
    );
    assert!(!our_output.status.success(), "ld64.lld 23 leaves `_d` undefined; bald bound it to {:?}", binds(&ours));
}

/// ld64.lld 23's `findDylib` looks a re-exported install name up first by its
/// basename in the `-L` (or, for a framework, `-F`) directories, then at its
/// absolute path, and only then among the documents of the stub that re-exports
/// it ("FIXME: Should this be further up?"). `libumb.tbd` re-exports
/// `/opt/libsub.dylib` and also inlines a document for it; with `-L dir`
/// holding a `libsub.tbd` that exports `_bar` and `_baz`, ld64.lld takes that
/// file and links.
#[test]
fn reexport_basename_in_search_path_wins_over_inlined_document() {
    let Some(t) = Md::with_tools() else { return };
    let root = sdk(&t);
    let umbrella = write(
        &t,
        "libumb.tbd",
        &(document("/opt/libumb.dylib", &["/opt/libsub.dylib"], &["_foo"])
            + &document("/opt/libsub.dylib", &[], &["_bar"])
            + "...\n"),
    );
    write(&t, "L/libsub.tbd", &(document("/opt/libsub.dylib", &[], &["_bar", "_baz"]) + "...\n"));
    let main = caller(&t, "main", &["_foo", "_bar", "_baz"]);
    let search = t.path("L");
    let args = [main.to_str().unwrap(), umbrella.to_str().unwrap(), "-L", search.to_str().unwrap()];
    let ((reference, reference_output), (_, our_output)) = link_both(&t, &root, &args);
    assert_success(&reference_output, "ld64.lld");
    assert_eq!(binds(&reference), pairs(&[("libumb", "_bar"), ("libumb", "_baz"), ("libumb", "_foo")]));
    assert_success(&our_output, "bald (ld64.lld 23 finds the re-export in -L before the inlined document)");
}

/// Without `-dead_strip_dylibs` ld64.lld 23 (like ld64) keeps the load command of
/// every explicitly linked dylib, used or not. A symbol-level
/// `$ld$previous$<path>$$1$10.0$13.0$_x$` directive only moves `_x` to the previous
/// install name; it does not make the library itself optional.
#[test]
fn symbol_level_previous_directive_keeps_unused_explicit_library() {
    let Some(t) = Md::with_tools() else { return };
    let root = sdk(&t);
    let library = write(
        &t,
        "libp.tbd",
        &(document("/usr/local/lib/libp.dylib", &[], &["_x", "_y", "$ld$previous$/prev/libp.dylib$$1$10.0$13.0$_x$"])
            + "...\n"),
    );
    let main = caller(&t, "main", &[]);
    let args = [main.to_str().unwrap(), library.to_str().unwrap()];
    let ((reference, reference_output), (ours, our_output)) = link_both(&t, &root, &args);
    assert_success(&reference_output, "ld64.lld");
    let expected = vec!["/usr/lib/libSystem.B.dylib".to_owned(), "/usr/local/lib/libp.dylib".to_owned()];
    assert_eq!(loaded(&reference), expected, "reference load commands");
    assert_success(&our_output, "bald");
    assert_eq!(loaded(&ours), expected, "an unused explicit dylib keeps its load command");
}

/// ld64.lld 23 decides whether a re-exported library is linked implicitly
/// (`isImplicitlyLinked`, a public `/usr/lib/<name>` or system framework
/// location) from the install name the library declares, before its
/// `$ld$install_name$` / `$ld$previous$` symbols rename it. `-lu` names
/// `/usr/lib/libu.dylib`, which re-exports `/usr/lib/libv.dylib`, whose
/// `$ld$install_name$os11.0$/usr/local/lib/libmoved.dylib` applies at 11.0:
/// ld64.lld links libv directly under its new name and binds `_v` to it.
#[test]
fn install_name_directive_keeps_public_reexport_implicitly_linked() {
    let Some(t) = Md::with_tools() else { return };
    let root = sdk(&t);
    write(&t, "sdk/usr/lib/libu.tbd", &(document("/usr/lib/libu.dylib", &["/usr/lib/libv.dylib"], &["_u"]) + "...\n"));
    write(
        &t,
        "sdk/usr/lib/libv.tbd",
        &(document("/usr/lib/libv.dylib", &[], &["_v", "$ld$install_name$os11.0$/usr/local/lib/libmoved.dylib"])
            + "...\n"),
    );
    let main = caller(&t, "main", &["_v"]);
    let args = [main.to_str().unwrap(), "-lu"];
    let ((reference, reference_output), (ours, our_output)) = link_both(&t, &root, &args);
    assert_success(&reference_output, "ld64.lld");
    assert_eq!(binds(&reference), pairs(&[("libmoved", "_v")]), "reference binds");
    assert_success(&our_output, "bald");
    assert_eq!(
        (binds(&ours), loaded(&ours)),
        (binds(&reference), loaded(&reference)),
        "a renamed public re-export is still linked implicitly"
    );
}

/// ld64.lld 23 records a `$ld$hide$` name in the exporting file, the umbrella,
/// and skips that name in every library whose symbols the umbrella exports,
/// including the re-exported ones it loads afterwards (ld64's
/// `containsOrReExports` likewise checks `_ignoreExports` before the
/// re-exports). `libA.tbd` has `$ld$hide$os11.0$_x` and re-exports
/// `/opt/libB.dylib`, which exports `_x`; at 11.0 ld64.lld reports `_x`
/// undefined.
#[test]
fn umbrella_hide_directive_hides_reexported_symbol() {
    let Some(t) = Md::with_tools() else { return };
    let root = sdk(&t);
    let a = write(
        &t,
        "libA.tbd",
        &(document("/opt/libA.dylib", &["/opt/libB.dylib"], &["_a", "$ld$hide$os11.0$_x"]) + "...\n"),
    );
    write(&t, "sdk/opt/libB.tbd", &(document("/opt/libB.dylib", &[], &["_x"]) + "...\n"));
    let main = caller(&t, "main", &["_x"]);
    let args = [main.to_str().unwrap(), a.to_str().unwrap()];
    let ((_, reference_output), (ours, our_output)) = link_both(&t, &root, &args);
    let reference_error = String::from_utf8_lossy(&reference_output.stderr);
    assert!(
        !reference_output.status.success() && reference_error.contains("undefined symbol: _x"),
        "reference: {reference_error}"
    );
    assert!(!our_output.status.success(), "ld64.lld 23 hides `_x`; bald bound it: {:?}", binds(&ours));
}

/// ld-1230 links without a dylib's missing dependency, and reports only the
/// symbols that needed it. ld64.lld 23 refuses the link.
#[test]
fn flat_namespace_goes_without_a_missing_binary_dependency() {
    let Some(t) = Md::with_tools() else { return };
    let root = sdk(&t);
    let dependency_object = t.compile(
        &["clang", "-target", "arm64-apple-macos11"],
        "dep.s",
        ".globl _dep\n.p2align 2\n_dep:\n  ret\n",
        &[],
    );
    let top_object = t.compile(
        &["clang", "-target", "arm64-apple-macos11"],
        "top.s",
        ".globl _top\n.p2align 2\n_top:\n  b _dep\n",
        &[],
    );
    let dependency = t.path("libdep.dylib");
    let output = link(
        &bald_executable(),
        &root,
        &dependency,
        &["-dylib", "-install_name", "/nonexistent/libdep.dylib", dependency_object.to_str().unwrap()],
    );
    assert_success(&output, "bald libdep");
    let top = t.path("libtop.dylib");
    let output = link(
        &bald_executable(),
        &root,
        &top,
        &["-dylib", "-install_name", "/opt/libtop.dylib", top_object.to_str().unwrap(), dependency.to_str().unwrap()],
    );
    assert_success(&output, "bald libtop");
    std::fs::remove_file(&dependency).unwrap();
    let main = caller(&t, "main", &["_top"]);
    let args = ["-flat_namespace", main.to_str().unwrap(), top.to_str().unwrap()];
    let ((_, reference_output), (_, our_output)) = link_both(&t, &root, &args);
    let reference_error = String::from_utf8_lossy(&reference_output.stderr);
    assert!(
        !reference_output.status.success() && reference_error.contains("unable to locate library"),
        "reference: {reference_error}"
    );
    assert_success(&our_output, "bald");
    let main = caller(&t, "both", &["_top", "_dep"]);
    let output = link(
        &bald_executable(),
        &root,
        &t.path("both"),
        &["-flat_namespace", main.to_str().unwrap(), top.to_str().unwrap()],
    );
    let error = String::from_utf8_lossy(&output.stderr);
    assert!(!output.status.success() && error.contains("_dep"), "{error}");
}

/// ld64.lld 23 (`DylibFile::checkAppExtensionSafety`, run for every
/// `DylibFile`, re-exported ones included) warns "using
/// '-application_extension' with unsafe dylib" for each loaded library that is
/// not marked app-extension safe, as ld64 does.
#[test]
fn application_extension_warns_about_unsafe_reexported_library() {
    let Some(t) = Md::with_tools() else { return };
    let root = sdk(&t);
    let umbrella = write(&t, "libw.tbd", &(document("/opt/libw.dylib", &["/opt/libsub.dylib"], &["_w"]) + "...\n"));
    let unsafe_stub = document("/opt/libsub.dylib", &[], &["_sub"]).replace(
        "targets: [ arm64-macos ]\ninstall-name",
        "targets: [ arm64-macos ]\nflags: [ not_app_extension_safe ]\ninstall-name",
    );
    write(&t, "sdk/opt/libsub.tbd", &(unsafe_stub + "...\n"));
    let main = caller(&t, "main", &["_w", "_sub"]);
    let args = ["-application_extension", main.to_str().unwrap(), umbrella.to_str().unwrap()];
    let ((_, reference_output), (_, our_output)) = link_both(&t, &root, &args);
    assert_success(&reference_output, "ld64.lld");
    let reference_error = String::from_utf8_lossy(&reference_output.stderr);
    assert!(reference_error.contains("unsafe dylib") && reference_error.contains("libsub"), "{reference_error}");
    assert_success(&our_output, "bald");
    let our_error = String::from_utf8_lossy(&our_output.stderr);
    assert!(
        our_error.contains("unsafe dylib") && our_error.contains("libsub"),
        "ld64.lld 23 warns about the unsafe re-exported libsub.dylib; bald printed: {our_error:?}"
    );
}

/// ld64.lld 23 (`findFramework`, via `resolveDylibPath`) looks for `-framework
/// Foo` only at `<dir>/Foo.framework/Foo` (as `Foo.tbd`, then the binary) in
/// each `-F` directory in order, as ld64 does; the top-level entry is the
/// framework's symlink to its current version. With `-F C -F A`, where
/// `C/Foo.framework` has only `Versions/Current/Foo.tbd` and
/// `A/Foo.framework/Foo.tbd` is complete, ld64.lld links A's framework.
#[test]
fn framework_search_ignores_versions_current_without_top_level_entry() {
    let Some(t) = Md::with_tools() else { return };
    let root = sdk(&t);
    write(&t, "C/Foo.framework/Versions/Current/Foo.tbd", &(document("/fw/C/Foo", &[], &["_foo"]) + "...\n"));
    write(&t, "A/Foo.framework/Foo.tbd", &(document("/fw/A/Foo", &[], &["_foo"]) + "...\n"));
    let main = caller(&t, "main", &["_foo"]);
    let (c, a) = (t.path("C"), t.path("A"));
    let args = [main.to_str().unwrap(), "-F", c.to_str().unwrap(), "-F", a.to_str().unwrap(), "-framework", "Foo"];
    let ((reference, reference_output), (ours, our_output)) = link_both(&t, &root, &args);
    assert_success(&reference_output, "ld64.lld");
    let expected = vec!["/fw/A/Foo".to_owned(), "/usr/lib/libSystem.B.dylib".to_owned()];
    assert_eq!(loaded(&reference), expected, "reference load commands");
    assert_success(&our_output, "bald");
    assert_eq!(loaded(&ours), expected, "-framework Foo resolves to A/Foo.framework/Foo.tbd");
}

/// ld64 and ld64.lld apply `-framework Foo,_debug` only once
/// `<dir>/Foo.framework/Foo` itself resolves, looking beside its real path:
/// an SDK framework with only `Foo.tbd` links `Foo`, even when a
/// `Foo_debug.tbd` sits beside it.
#[test]
fn framework_suffixes_need_the_binary_they_vary() {
    let Some(t) = Md::with_tools() else { return };
    let root = sdk(&t);
    write(&t, "F/Foo.framework/Foo.tbd", &(document("/fw/Foo", &[], &["_foo"]) + "...\n"));
    write(&t, "F/Foo.framework/Foo_debug.tbd", &(document("/fw/Foo_debug", &[], &["_foo"]) + "...\n"));
    let main = caller(&t, "main", &["_foo"]);
    let f = t.path("F");
    let args = [main.to_str().unwrap(), "-F", f.to_str().unwrap(), "-framework", "Foo,_debug"];
    let ((reference, reference_output), (ours, our_output)) = link_both(&t, &root, &args);
    assert_success(&reference_output, "ld64.lld");
    let expected = vec!["/fw/Foo".to_owned(), "/usr/lib/libSystem.B.dylib".to_owned()];
    assert_eq!(loaded(&reference), expected, "reference load commands");
    assert_success(&our_output, "bald");
    assert_eq!(loaded(&ours), expected, "Foo has no binary for _debug to vary");
}

/// Apple's linkers search a public library that others only pass on after the
/// whole command line. ld-1167.5 and ld64-955.13 were measured on macOS on
/// 2026-12-30: `_bar` comes from libB here, although the earlier `libfoo.tbd`
/// passes on `/usr/lib/libbar.dylib`, which has it too. ld64.lld 23 loads
/// libbar together with libfoo and takes `_bar` from there.
#[test]
fn library_that_another_passes_on_resolves_after_later_explicit_library() {
    let Some(t) = Md::with_tools() else { return };
    let root = sdk(&t);
    let foo =
        write(&t, "libfoo.tbd", &(document("/opt/libfoo.dylib", &["/usr/lib/libbar.dylib"], &["_foo"]) + "...\n"));
    write(&t, "sdk/usr/lib/libbar.tbd", &(document("/usr/lib/libbar.dylib", &[], &["_bar"]) + "...\n"));
    let b = write(&t, "libB.tbd", &(document("/opt/libB.dylib", &[], &["_bar"]) + "...\n"));
    let main = caller(&t, "main", &["_foo", "_bar"]);
    let args = [main.to_str().unwrap(), foo.to_str().unwrap(), b.to_str().unwrap()];
    let ((reference, reference_output), (ours, our_output)) = link_both(&t, &root, &args);
    assert_success(&reference_output, "ld64.lld");
    assert_eq!(binds(&reference), pairs(&[("libbar", "_bar"), ("libfoo", "_foo")]), "reference binds");
    assert_success(&our_output, "bald");
    assert_eq!(binds(&ours), pairs(&[("libB", "_bar"), ("libfoo", "_foo")]), "libbar isn't on the command line");
}

/// The rest of that order, as ld-1167.5 has it (2026-12-30): an archive after
/// the library is searched first too, unless a private part of the library,
/// such as `_malloc`'s in libSystem, has the name. Among libraries that others
/// pass on, the nearer level comes first, then the one passed on by the library
/// whose install name comes first, and then the order of the list, which is
/// sorted if it comes from a stub.
#[test]
fn libraries_that_others_pass_on_are_searched_in_apples_order() {
    let Some(t) = Md::with_tools() else { return };
    let root = sdk(&t);
    let own = t.compile(
        &["clang", "-target", "arm64-apple-macos11"],
        "own.s",
        ".globl _f\n.p2align 2\n_f:\n  ret\n.subsections_via_symbols\n",
        &[],
    );
    t.archive("libL.a", &[&own]);
    let asks = t.compile(
        &["clang", "-target", "arm64-apple-macos11"],
        "asks.s",
        ".globl _g\n.p2align 2\n_g:\n  ret\n.linker_option \"-lB\"\n.subsections_via_symbols\n",
        &[],
    );
    t.archive("libM.a", &[&asks]);
    let path = |name: char| {
        if name == 'P' { "/usr/lib/system/libP.dylib".into() } else { format!("/usr/lib/lib{name}.dylib") }
    };
    // Which library passes on which, who has `_f`, the command, what `main`
    // asks for in linker options, and where `_f` comes from. L is the archive,
    // P is private, and the member of M has `_g` and asks for B.
    for (passes, has, line, asked, from) in [
        (&[('A', "X")][..], "X", "AL", "", None),
        (&[('A', "X")], "X", "AXL", "", Some("libX")),
        (&[('A', "X")], "X", "ALX", "", None),
        (&[('A', "X")], "X", "A", "", Some("libX")),
        (&[('A', "P")], "P", "AL", "", Some("libA")),
        (&[('A', "P"), ('P', "X")], "X", "AL", "", None),
        (&[('A', "X")], "XY", "AYX", "", Some("libY")),
        (&[('A', "Y"), ('B', "X")], "XY", "BA", "", Some("libY")),
        (&[('A', "YX")], "XY", "A", "", Some("libX")),
        (&[('A', "WY"), ('W', "X")], "XY", "A", "", Some("libY")),
        // Options come after all that the command brings in, sorted by name,
        // with what they pass on at the end, too.
        (&[], "AB", "", "BA", Some("libA")),
        (&[('A', "X")], "XB", "A", "B", Some("libX")),
        (&[('A', "X")], "XB", "A", "XB", Some("libB")),
        (&[('A', "X")], "XY", "", "AY", Some("libY")),
        (&[('A', "X")], "X", "A", "L", Some("libX")),
        (&[('A', "X")], "X", "", "AL", None),
        (&[], "Y", "", "YL", None),
        // A member's options come later than those of the command's objects.
        (&[], "BY", "M", "Y", Some("libY")),
        (&[('Y', "X")], "BX", "M", "Y", Some("libX")),
    ] {
        for name in "ABPWXY".chars() {
            let listed: Vec<String> = (passes.iter().filter(|(library, _)| *library == name))
                .flat_map(|(_, list)| list.chars().map(path))
                .collect();
            let listed: Vec<&str> = listed.iter().map(String::as_str).collect();
            let exports = [format!("_{name}"), "_f".to_owned()];
            let exports: Vec<&str> =
                exports[..if has.contains(name) { 2 } else { 1 }].iter().map(String::as_str).collect();
            let file = format!("sdk{}", path(name).replace(".dylib", ".tbd"));
            write(&t, &file, &(document(&path(name), &listed, &exports) + "...\n"));
        }
        let options: String = asked.chars().map(|name| format!(".linker_option \"-l{name}\"\n")).collect();
        let calls = if line == "M" { "  bl _g\n" } else { "" };
        let main = t.compile(
            &["clang", "-target", "arm64-apple-macos11"],
            "main.s",
            &format!(".globl _main\n.p2align 2\n_main:\n  bl _f\n{calls}  ret\n{options}"),
            &[],
        );
        let search = format!("-L{}", t.path("").display());
        let libraries: Vec<String> = line.chars().map(|name| format!("-l{name}")).collect();
        let mut args = vec![main.to_str().unwrap(), &search];
        args.extend(libraries.iter().map(String::as_str));
        let ours = t.path("bald.out");
        assert_success(&link(&bald_executable(), &root, &ours, &args), "bald");
        let expected: Vec<_> = from.iter().map(|library| ((*library).to_owned(), "_f".to_owned())).collect();
        assert_eq!(binds(&ours), expected, "{passes:?}, _f in {has}, {line}, options {asked}");
    }
}

/// A text stub cut short lost exports and re-exports without a word, and an
/// unreadable `tbd-version` or a scalar where a list belongs was read as if
/// it were right. ld64.lld loads none of these.
#[test]
fn truncated_and_malformed_stubs_are_refused() {
    bald_test_support_host_tools::skip_unless!(
        reference_lld_path(Flavor::Ld64Lld).exists(),
        "skipping: reference ld64.lld unavailable"
    );
    let t = Md::new();
    let root = sdk(&t);
    let main = caller(&t, "main", &["_foo"]);
    let whole = document("/usr/lib/libFoo.dylib", &[], &["_foo"]) + "...\n";
    for (text, message) in [
        (whole.clone(), None),
        (whole.replace("...\n", ""), Some("truncated")),
        (whole.replace("tbd-version: 4", "tbd-version: four"), Some("invalid tbd-version")),
        (whole.replace("[ '_foo' ]", "_foo"), Some("`symbols` is not a list")),
    ] {
        let stub = write(&t, "libFoo.tbd", &text);
        let args = [main.to_str().unwrap(), stub.to_str().unwrap()];
        let ((_, reference), (_, ours)) = link_both(&t, &root, &args);
        let stderr = String::from_utf8_lossy(&ours.stderr);
        assert_eq!(reference.status.success(), message.is_none(), "{}", String::from_utf8_lossy(&reference.stderr));
        assert_eq!(ours.status.success(), message.is_none(), "{stderr}");
        assert!(message.is_none_or(|message| stderr.contains(message)), "{stderr}");
    }
}
