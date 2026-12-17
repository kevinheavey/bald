#![cfg(any(target_os = "linux", windows))]
use std::path::{Path, PathBuf};

use crate::support::{link_with_puts, target};
use bald_test_support_macho::image::symbol_table;
use bald_test_support_macho::macho::Md;
use bald_test_support_macho::tbd::Tbd;

/// A text stub named `file` with `install` as its install name, exporting `symbols`.
fn write_stub(dir: &Path, file: &str, install: &str, symbols: &str) -> PathBuf {
    Tbd::new(install, symbols).version("1").write(dir.join(file))
}

/// Names the image's symbol table defines (any section symbol).
fn defined_names(path: &Path) -> Vec<String> {
    symbol_table(&std::fs::read(path).unwrap())
        .into_iter()
        .filter(|s| s.n_type & 0x0e == 0x0e)
        .map(|s| s.name)
        .collect()
}

/// A clang module `Foo` whose map says `link "foo"`, so an object that
/// imports it carries an `LC_LINKER_OPTION` `-lfoo`.
fn write_autolinking_module(t: &Md) -> PathBuf {
    let inc = t.path("inc");
    std::fs::create_dir_all(&inc).unwrap();
    std::fs::write(inc.join("foo.h"), "int f(void);\n").unwrap();
    std::fs::write(inc.join("module.modulemap"), "module Foo {\n  header \"foo.h\"\n  link \"foo\"\n  export *\n}\n")
        .unwrap();
    inc
}

/// Compile `src` (which includes `<foo.h>`) with clang modules, auto-linking `-lfoo`.
fn compile_with_module(t: &Md, arch: &str, name: &str, src: &str) -> PathBuf {
    let inc = write_autolinking_module(t);
    let cache = t.path(&format!("mcache_{arch}"));
    let modules = [
        "-fmodules".to_string(),
        format!("-fmodules-cache-path={}", cache.display()),
        format!("-I{}", inc.display()),
        "-O1".to_string(),
    ];
    let flags: Vec<&str> = modules.iter().map(String::as_str).collect();
    t.compile(&["clang", "-target", &target(arch)], name, src, &flags)
}

/// ld64 and ld64.lld 23 search auto-linked libraries (`LC_LINKER_OPTION`, here
/// from a clang module map's `link "foo"`) only after every command-line input,
/// and only for names still undefined then (ld64.lld's
/// `resolveLCLinkerOptions`; ld64 adds them to the search list last). When a
/// dylib on the command line exports `f`, a call to `f` from an object that
/// auto-links a static `libfoo.a` that also defines `f` binds to the dylib, and
/// `libfoo.a(foo.o)` is never loaded.
#[test]
fn auto_linked_archive_does_not_override_a_command_line_dylib() {
    let Some(t) = Md::with_tools() else { return };
    let libs = t.path("libs");
    let bar = write_stub(&libs, "libbar.tbd", "/usr/lib/libbar.dylib", "_f");
    for arch in ["arm64", "x86_64"] {
        let main = compile_with_module(
            &t,
            arch,
            &format!("main_{arch}.c"),
            "#include <foo.h>\nint main(void) { return f(); }\n",
        );
        let foo = t.compile(
            &["clang", "-target", &target(arch)],
            &format!("foo_{arch}.c"),
            "int foo_marker = 1;\nint f(void) { return 2; }\n",
            &["-O1"],
        );
        let archdir = t.path(&format!("a_{arch}"));
        std::fs::create_dir_all(&archdir).unwrap();
        t.archive(&format!("a_{arch}/libfoo.a"), &[&foo]);
        let dir = format!("-L{}", archdir.display());
        for (tag, inputs) in [("after", [&main, &bar]), ("before", [&bar, &main])] {
            let inputs: Vec<&Path> = inputs.into_iter().map(PathBuf::as_path).collect();
            let (path, out) = link_with_puts(&t, &format!("{tag}_{arch}"), arch, &inputs, &[&dir], "1");
            assert!(out.status.success(), "{arch} {tag}: {}", String::from_utf8_lossy(&out.stderr));
            let names = defined_names(&path);
            assert!(
                !names.iter().any(|n| n == "_foo_marker" || n == "_f"),
                "{arch} {tag}: `_f` is exported by the command-line libbar.dylib, so ld64 and ld64.lld 23 bind \
                 the call to it and never load the auto-linked libfoo.a(foo.o); bald loaded foo.o and calls its \
                 static `_f`: defined {names:?}"
            );
        }
    }
}

/// `-ObjC` loads every Objective-C member of the archives the command line
/// names.
#[test]
fn objc_flag_does_not_load_members_of_auto_linked_archives() {
    let Some(t) = Md::with_tools() else { return };
    let libs = t.path("libs");
    write_stub(&libs, "libobjc.tbd", "/usr/lib/libobjc.A.dylib", "_objc_msgSend, __objc_empty_cache");
    let objc = format!("-L{}", libs.display());
    for arch in ["arm64", "x86_64"] {
        let main = compile_with_module(
            &t,
            arch,
            &format!("main_{arch}.c"),
            "#include <foo.h>\nint main(void) { return 0; }\n",
        );
        let cat = t.compile(
            &["clang", "-target", &target(arch)],
            &format!("cat_{arch}.m"),
            "__attribute__((objc_root_class)) @interface Root @end\n@implementation Root @end\n\
             @interface Cat : Root @end\n@implementation Cat\n+ (int)x { return 1; }\n@end\n\
             int unrelated_c(void) { return 4; }\n",
            &["-O1"],
        );
        let archdir = t.path(&format!("a_{arch}"));
        std::fs::create_dir_all(&archdir).unwrap();
        t.archive(&format!("a_{arch}/libfoo.a"), &[&cat]);
        let dir = format!("-L{}", archdir.display());
        let (path, out) =
            link_with_puts(&t, &format!("objc_{arch}"), arch, &[&main], &[&dir, &objc, "-lobjc", "-ObjC"], "1");
        assert!(out.status.success(), "{arch}: {}", String::from_utf8_lossy(&out.stderr));
        let names = defined_names(&path);
        assert!(
            !names.iter().any(|n| n == "_OBJC_CLASS_$_Cat" || n == "_unrelated_c"),
            "{arch}: `-ObjC` does not apply to the auto-linked libfoo.a, so ld64 and ld64.lld 23 leave its \
             unreferenced Objective-C member out; bald loaded it: defined {names:?}"
        );
    }
}

/// One `LC_LINKER_OPTION` can carry several options (`.linker_option
/// "-lfoo", "-lbar"`); ld64 and ld64.lld take every one of them. Bald took
/// only the first, so `_bar_sym` (exported only by libbar) was undefined.
#[test]
fn every_option_of_a_linker_option_command_is_auto_linked() {
    let Some(t) = Md::with_tools() else { return };
    let libs = t.path("libs");
    write_stub(&libs, "libfoo.tbd", "/usr/lib/libfoo.dylib", "_foo_sym");
    write_stub(&libs, "libbar.tbd", "/usr/lib/libbar.dylib", "_bar_sym");
    let main = t.compile(
        &["clang", "-target", &target("arm64")],
        "multi.s",
        ".linker_option \"-lfoo\", \"-lbar\"\n.text\n.globl _main\n_main:\n  adrp x0, _bar_sym@GOTPAGE\n  ret\n",
        &[],
    );
    let dir = format!("-L{}", libs.display());
    let (_, out) = link_with_puts(&t, "multi", "arm64", &[&main], &[&dir], "1");
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
}

/// An object's linker option other than `-l` or `-framework` is ignored,
/// as ld64 ignores it, but with a warning: a dropped `-weak_framework`
/// otherwise linked its framework strong, or not at all, without a word.
#[test]
fn unsupported_linker_options_are_ignored_with_a_warning() {
    let Some(t) = Md::with_tools() else { return };
    let main = t.compile(
        &["clang", "-target", &target("arm64")],
        "weak.s",
        ".linker_option \"-weak_framework\", \"Foo\"\n.text\n.globl _main\n_main:\n  ret\n",
        &[],
    );
    let (_, out) = link_with_puts(&t, "weak", "arm64", &[&main], &[], "1");
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(out.status.success(), "{stderr}");
    assert!(stderr.contains("unknown linker option ignored: '-weak_framework Foo'"), "{stderr}");
}

/// Clang writes autolink options into bitcode as `!llvm.linker.options`.
/// Their irsymtab string is filled for COFF only, so bald took it as
/// "none" for Mach-O bitcode and never linked the library.
#[test]
fn bitcode_linker_options_are_auto_linked() {
    let Some(t) = Md::with_tools() else { return };
    let libs = t.path("libs");
    write_stub(&libs, "libbar.tbd", "/usr/lib/libbar.dylib", "_barfn");
    let tgt = target("arm64");
    let ir = t.path("auto.ll");
    let output = std::process::Command::new("clang")
        .args(["-target", &tgt, "-O1", "-S", "-emit-llvm", "-x", "c", "-", "-o"])
        .arg(&ir)
        .stdin(std::process::Stdio::piped())
        .spawn()
        .and_then(|mut child| {
            use std::io::Write as _;
            child.stdin.take().unwrap().write_all(b"extern int barfn(void);\nint main(void) { return barfn(); }\n")?;
            child.wait_with_output()
        })
        .unwrap();
    assert!(output.status.success(), "{}", String::from_utf8_lossy(&output.stderr));
    let mut text = std::fs::read_to_string(&ir).unwrap();
    text.push_str("!llvm.linker.options = !{!100}\n!100 = !{!\"-lbar\"}\n");
    std::fs::write(&ir, text).unwrap();
    for lto in ["-flto=full", "-flto=thin"] {
        let object = t.path(&format!("auto{}.o", &lto[6..]));
        let output = std::process::Command::new("clang")
            .args(["-target", &tgt, lto, "-c"])
            .arg(&ir)
            .arg("-o")
            .arg(&object)
            .output()
            .unwrap();
        assert!(output.status.success(), "{}", String::from_utf8_lossy(&output.stderr));
        let dir = format!("-L{}", libs.display());
        let (path, out) = link_with_puts(&t, &format!("auto{}", &lto[6..]), "arm64", &[&object], &[&dir], "1");
        assert!(out.status.success(), "{lto}: {}", String::from_utf8_lossy(&out.stderr));
        let image = std::fs::read(path).unwrap();
        assert!(image.windows(21).any(|w| w == b"/usr/lib/libbar.dylib"), "{lto}");
    }
}

/// Under flat lookup ld64 imports the selector stubs' dispatcher even when
/// no input names `_objc_msgSend`. Bald bound `_objc_msgSend$foo` itself,
/// which no image exports.
#[test]
fn selector_stubs_import_the_dispatcher_by_flat_lookup() {
    let Some(t) = Md::with_tools() else { return };
    for arch in ["arm64", "x86_64"] {
        let call = if arch == "arm64" { "bl" } else { "callq" };
        let object = t.compile(
            &["clang", "-target", &target(arch)],
            &format!("stubs_{arch}.s"),
            &format!(".text\n.globl _call_foo\n_call_foo:\n  {call} _objc_msgSend$foo\n  ret\n"),
            &[],
        );
        let (path, out) = link_with_puts(
            &t,
            &format!("stubs_{arch}"),
            arch,
            &[&object],
            &["-dylib", "-undefined", "dynamic_lookup"],
            "1",
        );
        assert!(out.status.success(), "{arch}: {}", String::from_utf8_lossy(&out.stderr));
        assert!(!crate::support::binds_of(&path, "_objc_msgSend").is_empty(), "{arch}");
        assert!(crate::support::binds_of(&path, "_objc_msgSend$foo").is_empty(), "{arch}");
        let image = std::fs::read(&path).unwrap();
        assert!(bald_test_support_macho::image::section(&image, "__objc_stubs").is_some(), "{arch}");
    }
}

/// ld64 links a flat executable as if it referenced every import of each
/// flat dylib: the dylib's `_hook` loads an archive member and survives
/// LTO, where Bald dropped it and dyld then failed to find it. A two-level
/// executable does not look the dylib's imports up in itself.
#[test]
fn flat_dylib_imports_are_references_of_a_flat_executable() {
    let Some(t) = Md::with_tools() else { return };
    let tgt = target("arm64");
    let lib = t.compile(
        &["clang", "-target", &tgt],
        "flatlib.c",
        "int hook(void);\nint libfn(void) { return hook(); }\n",
        &[],
    );
    let flags = ["-dylib", "-flat_namespace", "-undefined", "suppress", "-install_name", "/tmp/libflat.dylib"];
    let (dylib, out) = link_with_puts(&t, "libflat.dylib", "arm64", &[&lib], &flags, "1");
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    // The flat dylib's own dependency, found through the SDK root.
    Tbd::new("/usr/lib/libSystem.B.dylib", "_puts, dyld_stub_binder")
        .version("1")
        .write(t.path("root/usr/lib/libSystem.B.tbd"));
    let root = t.path("root");
    let root = root.to_str().unwrap();
    let hook = "int hook(void) { return 42; }\n";
    let main = "int libfn(void);\nint main(void) { return libfn(); }\n";
    for lto in ["-flto=full", "-flto=thin"] {
        let object = t.compile(
            &["clang", "-target", &tgt, "-O2", lto],
            &format!("flatmain{}.c", &lto[6..]),
            &format!("{hook}{main}"),
            &[],
        );
        let (path, out) = link_with_puts(
            &t,
            &format!("flatlto{}", &lto[6..]),
            "arm64",
            &[&object, &dylib],
            &["-flat_namespace", "-syslibroot", root],
            "1",
        );
        assert!(out.status.success(), "{lto}: {}", String::from_utf8_lossy(&out.stderr));
        assert!(defined_names(&path).iter().any(|name| name == "_hook"), "{lto}");
    }
    let member = t.compile(&["clang", "-target", &tgt], "flathook.c", hook, &[]);
    let archive = t.archive("libflathook.a", &[&member]);
    let object = t.compile(&["clang", "-target", &tgt], "flatmain.c", main, &[]);
    for (namespace, loaded) in [("-flat_namespace", true), ("-twolevel_namespace", false)] {
        let (path, out) = link_with_puts(
            &t,
            &format!("flatar{namespace}"),
            "arm64",
            &[&object, &dylib, &archive],
            &[namespace, "-syslibroot", root],
            "1",
        );
        assert!(out.status.success(), "{namespace}: {}", String::from_utf8_lossy(&out.stderr));
        assert_eq!(defined_names(&path).iter().any(|name| name == "_hook"), loaded, "{namespace}");
    }
}

/// ld64 matches a binary dylib's `$ld$hide$os<version>$` against the
/// target's `major.minor` text, so `os13.0` hides `_gone` from a 13.0.1
/// link, where an exact version match kept it.
#[test]
fn binary_dylib_os_directives_match_major_minor() {
    let Some(t) = Md::with_tools() else { return };
    let tgt = target("arm64");
    let source = ".text\n.globl _gone, \"$ld$hide$os13.0$_gone\"\n_gone:\n\"$ld$hide$os13.0$_gone\":\n  ret\n";
    let lib = t.compile(&["clang", "-target", &tgt], "ldhide.s", source, &[]);
    let flags = ["-dylib", "-install_name", "/tmp/libldhide.dylib"];
    let (dylib, out) = link_with_puts(&t, "libldhide.dylib", "arm64", &[&lib], &flags, "1");
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    let main = t.compile(
        &["clang", "-target", &tgt],
        "ldhidemain.c",
        "void gone(void);\nint main(void) { gone(); return 0; }\n",
        &[],
    );
    for (version, hidden) in [("13.0.1", true), ("12.0", false)] {
        let system = Tbd::new("/usr/lib/libSystem.B.dylib", "_puts, dyld_stub_binder").version("1");
        let (_, out) = crate::support::link_with_stub(
            &t,
            &format!("ldhide{version}"),
            "arm64",
            &[&main, &dylib],
            &[],
            version,
            system,
        );
        let log = String::from_utf8_lossy(&out.stderr);
        assert_eq!(!out.status.success() && log.contains("_gone"), hidden, "{version}: {log}");
    }
}

/// Each dylib load command's kind and install name.
fn dylib_loads(path: &Path) -> Vec<(String, String)> {
    let text = bald_test_support_macho::macho::objdump(&["--macho", "--private-headers"], path);
    let mut loads = Vec::new();
    let mut command = None;
    for line in text.lines().map(str::trim) {
        if let Some(cmd) = line.strip_prefix("cmd ") {
            command = Some(cmd.trim().to_owned());
        } else if let (Some(name), Some(cmd)) = (line.strip_prefix("name "), &command) {
            loads.push((cmd.clone(), name.split(" (offset").next().unwrap().to_owned()));
        }
    }
    loads
}

/// ld64 re-exports a linked library whose parent umbrella (`LC_SUB_FRAMEWORK`,
/// or a stub's `parent-umbrella`) is the leaf of the dylib being built.
#[test]
fn an_umbrella_reexports_its_sub_frameworks() {
    let Some(t) = Md::with_tools() else { return };
    let tgt = target("arm64");
    let sub = t.compile(&["clang", "-target", &tgt], "subfw.c", "int sub(void) { return 1; }\n", &[]);
    let flags = ["-dylib", "-install_name", "/Fw/Sub.framework/Sub", "-umbrella", "Umb"];
    let (binary, out) = link_with_puts(&t, "Sub", "arm64", &[&sub], &flags, "1");
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    let stub = t.path("Stub.tbd");
    std::fs::write(
        &stub,
        "--- !tapi-tbd\ntbd-version: 4\ntargets: [ arm64-macos ]\ninstall-name: /Fw/Stub.framework/Stub\n\
         parent-umbrella:\n  - targets: [ arm64-macos ]\n    umbrella: Umb\nexports:\n  - targets: [ arm64-macos ]\n    symbols: [ _stubbed ]\n...\n",
    )
    .unwrap();
    let main = t.compile(&["clang", "-target", &tgt], "umb.c", "int umb(void) { return 0; }\n", &[]);
    for (install, reexported) in [("/Fw/Umb.framework/Umb", true), ("/Fw/Other.framework/Other", false)] {
        let flags = ["-dylib", "-install_name", install];
        let (path, out) = link_with_puts(&t, "Umb", "arm64", &[&main, &binary, &stub], &flags, "1");
        assert!(out.status.success(), "{install}: {}", String::from_utf8_lossy(&out.stderr));
        let loads = dylib_loads(&path);
        for library in ["/Fw/Sub.framework/Sub", "/Fw/Stub.framework/Stub"] {
            let reexport = loads.iter().any(|(cmd, name)| cmd == "LC_REEXPORT_DYLIB" && name == library);
            assert_eq!(reexport, reexported, "{install} {library}: {loads:?}");
        }
    }
}

/// Only the parent umbrella a stub names for the link's target, in its own
/// main library, makes it a sub-framework: an entry for another
/// architecture, or an inlined library's, re-exported it (or, listed
/// first, kept the right entry from doing so).
#[test]
fn stub_umbrellas_count_only_for_the_linked_target() {
    let Some(t) = Md::with_tools() else { return };
    let tgt = target("arm64");
    let v4 = |first: &str, second: &str| {
        format!(
            "--- !tapi-tbd\ntbd-version: 4\ntargets: [ x86_64-macos, arm64-macos ]\ninstall-name: /Fw/V4.framework/V4\n\
             parent-umbrella:\n  - targets: [ x86_64-macos ]\n    umbrella: {first}\n  - targets: [ arm64-macos ]\n    \
             umbrella: {second}\nexports:\n  - targets: [ x86_64-macos, arm64-macos ]\n    symbols: [ _stubbed ]\n...\n"
        )
    };
    let inlined = r#"{"tapi_tbd_version": 5, "main_library": {"target_info": [{"target": "arm64-macos"}],
        "install_names": [{"name": "/Fw/V5.framework/V5"}], "exported_symbols": [{"text": {"global": ["_stubbed"]}}]},
        "libraries": [{"target_info": [{"target": "arm64-macos"}], "install_names": [{"name": "/Fw/In.framework/In"}],
        "parent_umbrellas": [{"umbrella": "Umb"}]}]}"#;
    let main = t.compile(&["clang", "-target", &tgt], "umb.c", "int umb(void) { return 0; }\n", &[]);
    for (stub, reexported) in [(v4("Umb", "Other"), false), (v4("Other", "Umb"), true), (inlined.to_owned(), false)] {
        let path = t.path("Lib.tbd");
        std::fs::write(&path, &stub).unwrap();
        let flags = ["-dylib", "-install_name", "/Fw/Umb.framework/Umb"];
        let (out_path, out) = link_with_puts(&t, "Umb", "arm64", &[&main, &path], &flags, "1");
        assert!(out.status.success(), "{stub}: {}", String::from_utf8_lossy(&out.stderr));
        let loads = dylib_loads(&out_path);
        let library = loads.iter().find(|(_, name)| name.starts_with("/Fw/V")).expect("the stub is linked");
        assert_eq!(library.0 == "LC_REEXPORT_DYLIB", reexported, "{stub}: {loads:?}");
    }
}

/// A weak library's re-exports are weak only where it links them
/// implicitly: one the command line also links strongly stays strong,
/// before or after its re-exporter (`-weak-lA -lB` made libB weak).
#[test]
fn explicit_libraries_keep_their_strength_beside_a_weak_reexporter() {
    let Some(t) = Md::with_tools() else { return };
    let tgt = target("arm64");
    let b = "--- !tapi-tbd\ntbd-version: 4\ntargets: [ arm64-macos ]\ninstall-name: /usr/lib/libB.dylib\n\
             exports:\n  - targets: [ arm64-macos ]\n    symbols: [ _b ]\n...\n";
    let a = "--- !tapi-tbd\ntbd-version: 4\ntargets: [ arm64-macos ]\ninstall-name: /x/libA.dylib\n\
             reexported-libraries:\n  - targets: [ arm64-macos ]\n    libraries: [ /usr/lib/libB.dylib ]\n\
             exports:\n  - targets: [ arm64-macos ]\n    symbols: [ _a ]\n...\n";
    std::fs::create_dir_all(t.path("sdk/usr/lib")).unwrap();
    for (path, text) in [("sdk/usr/lib/libB.tbd", b), ("sdk/libB.tbd", b), ("sdk/libA.tbd", a)] {
        std::fs::write(t.path(path), text).unwrap();
    }
    let main = t.compile(
        &["clang", "-target", &tgt],
        "main.c",
        "int a(void), b(void);\nint main(void) { return a() + b(); }\n",
        &[],
    );
    let root = t.path("sdk");
    for order in [["-weak-lA", "-lB"], ["-lB", "-weak-lA"]] {
        let flags = [order[0], order[1], "-syslibroot", root.to_str().unwrap()];
        let (out_path, out) = link_with_puts(&t, "out", "arm64", &[&main], &flags, "1");
        assert!(out.status.success(), "{order:?}: {}", String::from_utf8_lossy(&out.stderr));
        let loads = dylib_loads(&out_path);
        let command = |library: &str| loads.iter().find(|(_, name)| name == library).map(|(cmd, _)| cmd.as_str());
        assert_eq!(command("/usr/lib/libB.dylib"), Some("LC_LOAD_DYLIB"), "{order:?}: {loads:?}");
        assert_eq!(command("/x/libA.dylib"), Some("LC_LOAD_WEAK_DYLIB"), "{order:?}: {loads:?}");
    }
}

/// Turn `path`'s compressed link-edit data into classic: renumber its
/// `LC_DYLD_INFO_ONLY` as an ignored `LC_IDENT`, so readers take exports
/// from the symbol table, as from a dylib built before macOS 10.6.
fn make_classic(path: &Path) {
    let mut data = std::fs::read(path).unwrap();
    let word = |data: &[u8], at: usize| u32::from_le_bytes(data[at..at + 4].try_into().unwrap());
    let mut at = 32;
    for _ in 0..word(&data, 16) {
        if word(&data, at) == 0x8000_0022 {
            data[at..at + 4].copy_from_slice(&8u32.to_le_bytes());
        }
        at += word(&data, at + 4) as usize;
    }
    // Nor does such a dylib promise MH_NO_REEXPORTED_DYLIBS.
    let flags = word(&data, 24) & !0x10_0000;
    data[24..28].copy_from_slice(&flags.to_le_bytes());
    std::fs::write(path, data).unwrap();
}

/// ld64 lets a classic dylib with no `LC_REEXPORT_DYLIB` republish each
/// dependency whose `LC_SUB_FRAMEWORK` names the dylib's file leaf, as an
/// umbrella did before re-export commands.
#[test]
fn a_classic_umbrella_republishes_its_sub_frameworks() {
    let Some(t) = Md::with_tools() else { return };
    let tgt = target("arm64");
    let root = t.path("classic");
    Tbd::new("/usr/lib/libSystem.B.dylib", "_puts, dyld_stub_binder")
        .version("1")
        .write(root.join("usr/lib/libSystem.B.tbd"));
    let sysroot = root.to_str().unwrap();
    let sub = t.compile(&["clang", "-target", &tgt], "csub.c", "int sub(void) { return 1; }\n", &[]);
    let umb =
        t.compile(&["clang", "-target", &tgt], "cumb.c", "int sub(void);\nint umb(void) { return sub(); }\n", &[]);
    let main =
        t.compile(&["clang", "-target", &tgt], "cmain.c", "int sub(void);\nint main(void) { return sub(); }\n", &[]);
    for (umbrella, republished) in [("Umb", true), ("Other", false)] {
        let sub_path = root.join("Fw/Sub.framework/Sub");
        std::fs::create_dir_all(sub_path.parent().unwrap()).unwrap();
        let flags = ["-dylib", "-install_name", "/Fw/Sub.framework/Sub", "-umbrella", umbrella, "-no_fixup_chains"];
        let (built, out) = link_with_puts(&t, "csub.dylib", "arm64", &[&sub], &flags, "1");
        assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
        std::fs::copy(&built, &sub_path).unwrap();
        // The umbrella's own install name differs from its file leaf, so
        // only its dependents' rule applies.
        let flags = [
            "-dylib",
            "-install_name",
            "/Fw/Umb.framework/Versions/A/UmbLib",
            "-no_fixup_chains",
            "-syslibroot",
            sysroot,
        ];
        let (built, out) = link_with_puts(&t, "cumb.dylib", "arm64", &[&umb, &sub_path], &flags, "1");
        assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
        let umb_path = root.join("Fw/Umb.framework/Umb");
        std::fs::create_dir_all(umb_path.parent().unwrap()).unwrap();
        std::fs::copy(&built, &umb_path).unwrap();
        make_classic(&umb_path);
        let (_, out) = link_with_puts(
            &t,
            &format!("cmain{umbrella}"),
            "arm64",
            &[&main, &umb_path],
            &["-syslibroot", sysroot],
            "1",
        );
        let log = String::from_utf8_lossy(&out.stderr);
        assert_eq!(out.status.success(), republished, "{umbrella}: {log}");
        if !republished {
            assert!(log.contains("_sub"), "{log}");
        }
    }
}
