#![cfg(unix)]

use bald_binary_read::endian::{ByteOrder, Le};
use bald_test_support_base::bald_executable;
use bald_test_support_drivers::CheckedCommand;
use bald_test_support_macho::image::{read_at_vmaddr, symbol_table};
use bald_test_support_macho::macho::llvm_tool;
use std::path::Path;
use std::process::{Command, Output};

struct Project(tempfile::TempDir);
impl Project {
    fn new() -> Self {
        let p = Self(tempfile::tempdir().unwrap());
        p.compile("ballast", ".text\n.globl _anchor\n_anchor: ret\n.space 65536\n.section __TEXT,__kept,regular,pure_instructions+no_dead_strip\n.globl _kept_anchor\n_kept_anchor: ret\n.section __DATA,__ls,regular\n.globl _support_anchor\n_support_anchor: .quad 0\n.subsections_via_symbols\n");
        p
    }
    fn dir(&self) -> &Path {
        self.0.path()
    }
    fn compile(&self, name: &str, source: &str) {
        bald_test_support_incremental::compile_asm(self.dir(), "arm64-apple-macos11", name, source);
    }
    fn link(&self, flags: &[&str], fresh: bool) -> Output {
        Command::new(bald_executable())
            .current_dir(self.dir())
            .args(bald_test_support_incremental::SERIAL_INCREMENTAL)
            .args([
                "-arch",
                "arm64",
                "-platform_version",
                "macos",
                "11",
                "11",
                "-S",
                "-o",
                if fresh { "fresh" } else { "out" },
            ])
            .args(flags)
            .args(["edit.o", "ballast.o"])
            .env("BALD_CACHE", if fresh { "0" } else { "cache" })
            .output()
            .unwrap()
    }
    fn ok(&self, flags: &[&str], fresh: bool) -> String {
        let output = self.link(flags, fresh);
        assert!(output.status.success(), "{}", String::from_utf8_lossy(&output.stderr));
        String::from_utf8(output.stderr).unwrap()
    }
    fn value(&self, fresh: bool, name: &str) -> Option<Vec<u8>> {
        let image = std::fs::read(self.dir().join(if fresh { "fresh" } else { "out" })).unwrap();
        let symbol = symbol_table(&image).into_iter().find(|s| s.name == name)?;
        Some(read_at_vmaddr(&image, symbol.n_value, 8).unwrap().to_vec())
    }
}
const DYLIB: &[&str] = &["-dylib", "-install_name", "/roots"];

#[test]
fn removing_required_names_cannot_leave_stale_entry_or_initializer_metadata() {
    for requirement in [
        vec!["-static", "-e", "_required"],
        [DYLIB, &["-init", "_required"]].concat(),
        [DYLIB, &["-u", "_required"]].concat(),
        [DYLIB, &["-alias", "_required", "_alias"]].concat(),
        [DYLIB, &["-alias", "_alias", "_chain", "-alias", "_required", "_alias"]].concat(),
    ] {
        let p = Project::new();
        p.compile("edit", ".text\n.globl _required\n_required: ret\n");
        p.ok(&requirement, false);
        p.compile("edit", ".text\n.globl _replacement\n_replacement: ret\n");
        for fresh in [false, true] {
            let output = p.link(&requirement, fresh);
            if requirement.contains(&"-alias") {
                // As in ld64.lld, an undefined alias base is a warning. A
                // cached fallback must omit every alias just as a fresh link does.
                assert!(output.status.success(), "{}", String::from_utf8_lossy(&output.stderr));
                let image = std::fs::read(p.dir().join(if fresh { "fresh" } else { "out" })).unwrap();
                assert!(
                    !symbol_table(&image).iter().any(|s| matches!(s.name.as_str(), "_required" | "_alias" | "_chain"))
                );
                assert!(String::from_utf8_lossy(&output.stderr).contains("undefined base symbol"));
                continue;
            }
            assert!(
                !output.status.success(),
                "removed required symbol was accepted: {requirement:?}\n{}",
                String::from_utf8_lossy(&output.stderr)
            );
            let diagnostic = if requirement.contains(&"_chain") { "_alias" } else { "_required" };
            assert!(String::from_utf8_lossy(&output.stderr).contains(diagnostic));
        }
    }
}

/// Patching the object of an `-alias`'s target dropped the alias from the
/// record: a later object could then define the name again unreported, or
/// have its reference bound to a library's name instead.
#[test]
fn aliases_still_take_their_names_after_their_target_is_patched() {
    let p = Project::new();
    std::fs::write(
        p.dir().join("lib.tbd"),
        "--- !tapi-tbd\ntbd-version: 4\ntargets: [ arm64-macos ]\ninstall-name: '/lib.dylib'\nexports:\n  \
         - targets: [ arm64-macos ]\n    symbols: [ _alias ]\n...\n",
    )
    .unwrap();
    let flags = [DYLIB, &["-alias", "_target", "_alias", "other.o", "lib.tbd"]].concat();
    let target = |body: &str| p.compile("edit", &format!(".text\n.globl _target\n_target: {body}ret\n"));
    let other = ".text\n.globl _other\n_other: ret\n";
    for (edit, duplicate) in [(".globl _alias\n_alias: ret\n", true), (".data\n.quad _alias\n", false)] {
        p.compile("other", other);
        target("");
        p.ok(&flags, false);
        target("nop\n");
        let log = p.ok(&flags, false);
        assert!(log.contains("patch-link:"), "{log}");
        p.compile("other", &format!("{other}{edit}"));
        let output = p.link(&flags, false);
        let log = String::from_utf8_lossy(&output.stderr);
        assert_eq!(output.status.success(), !duplicate, "{log}");
        if duplicate {
            assert!(log.contains("duplicate symbol: _alias"), "{log}");
        } else {
            assert!(!log.contains("patch-link:"), "{log}");
        }
    }
}

#[test]
fn added_exports_and_retained_symbols_are_live_across_repeated_patches() {
    for (flags, attributes) in [
        ([DYLIB, &["-dead_strip"]].concat(), ".globl _new"),
        ([DYLIB, &["-dead_strip"]].concat(), ".no_dead_strip _new"),
        (
            [DYLIB, &["-dead_strip", "-exported_symbol", "_anchor"]].concat(),
            ".private_extern _new\n.no_dead_strip _new",
        ),
        (
            [DYLIB, &["-dead_strip", "-exported_symbol", "_anchor"]].concat(),
            ".section __TEXT,__kept,regular,pure_instructions+no_dead_strip\n.private_extern _new",
        ),
    ] {
        let p = Project::new();
        p.compile("edit", ".text\n.globl _old\n_old: ret\n.subsections_via_symbols\n");
        p.ok(&flags, false);
        for value in [42, 43, 44] {
            p.compile("edit", &format!(".text\n.globl _old\n_old: ret\n{attributes}\n_new: mov w0,#{value}\nret\n.subsections_via_symbols\n"));
            let log = p.ok(&flags, false);
            assert!(log.contains("patch-link:"), "{log}");
            p.ok(&flags, true);
            let current = p.value(false, "_new");
            assert!(current.is_some(), "patch lost a current root: {attributes}\n{log}");
            assert_eq!(current, p.value(true, "_new"));
            assert!(p.ok(&flags, false).contains("null-link:"));
        }
    }
}

#[test]
fn new_live_support_atoms_follow_current_dependencies() {
    for target in ["_old", "_anchor"] {
        let p = Project::new();
        let flags = [DYLIB, &["-dead_strip"]].concat();
        p.compile("edit", ".text\n.globl _old\n_old: ret\n");
        p.ok(&flags, false);
        p.compile("edit", &format!(".text\n.globl _old\n_old: ret\n.section __DATA,__ls,regular,live_support\n.private_extern _support\n_support: .quad {target}\n"));
        let log = p.ok(&flags, false);
        assert!(log.contains("patch-link:"), "{log}");
        p.ok(&flags, true);
        assert!(p.value(false, "_support").is_some(), "patch lost live_support to {target}: {log}");
        assert!(p.value(true, "_support").is_some());
    }
}

#[test]
fn executable_entry_candidates_cannot_disappear_or_change_silently() {
    use bald_test_support_macho::image::segments;
    use bald_test_support_macho::macho::Sdk;
    let sdk = Sdk::stand_in();
    let entry_word = |image: &[u8]| {
        let base = segments(image).into_iter().find(|s| s.name == "__TEXT").unwrap().vmaddr;
        let mut at = 32;
        loop {
            if Le::get_at::<u32>(image, at) == 0x8000_0028 {
                return Le::get_at::<u32>(
                    &read_at_vmaddr(image, base + Le::get_at::<u64>(image, at + 8), 4).unwrap(),
                    0,
                );
            }
            at += Le::get_at::<u32>(image, at + 4) as usize;
            assert!(at < image.len(), "missing LC_MAIN");
        }
    };
    for (extra, name, diagnostic) in [
        (vec![], "_main", "main"),
        (vec!["-e", "_required"], "_required", "required"),
        (vec!["-e", "_alias", "-alias", "_required", "_alias"], "_required", "alias"),
    ] {
        let p = Project::new();
        let flags = [&["-L", sdk.lib_dir(), "-lSystem"][..], &extra].concat();
        p.compile("edit", &format!(".text\n.globl {name}\n{name}: ret\n.subsections_via_symbols\n"));
        p.ok(&flags, false);
        p.compile("edit", ".text\n.globl _replacement\n_replacement: ret\n");
        for fresh in [false, true] {
            let result = p.link(&flags, fresh);
            assert!(
                !result.status.success(),
                "patch accepted a missing entry: {}",
                String::from_utf8_lossy(&result.stderr)
            );
            assert!(
                String::from_utf8_lossy(&result.stderr).contains(diagnostic),
                "{}",
                String::from_utf8_lossy(&result.stderr)
            );
        }
    }
    let p = Project::new();
    let flags = ["-L", sdk.lib_dir(), "-lSystem"];
    p.compile("edit", ".text\n.globl _main\n_main: mov w0,#42\nret\n.subsections_via_symbols\n");
    p.ok(&flags, false);
    p.compile(
        "edit",
        ".text\n.globl __start,_main\n__start: mov w0,#43\nret\n_main: mov w0,#42\nret\n.subsections_via_symbols\n",
    );
    let log = p.ok(&flags, false);
    p.ok(&flags, true);
    let word = |name| entry_word(&std::fs::read(p.dir().join(name)).unwrap());
    assert_eq!(word("out"), word("fresh"), "{log}");
    assert_eq!(word("out"), 0x5280_0000 | (42 << 5));
}

/// Under `-dead_strip` a patch keeps what the image kept, but a fresh link
/// strips what an edit no longer reaches. Dead bytes may stay; a definition
/// another object exports or a bind it holds may not, so a patch that would
/// keep one declines, and the full link matches a fresh one.
#[test]
fn dead_strip_patches_do_not_keep_exports_or_binds_nothing_reaches() {
    use bald_test_support_macho::macho::Sdk;
    let sdk = Sdk::stand_in();
    let flags = ["-dead_strip", "-L", sdk.lib_dir(), "-lSystem"];
    let p = Project::new();
    let names = |fresh: bool| -> Vec<String> {
        let image = std::fs::read(p.dir().join(if fresh { "fresh" } else { "out" })).unwrap();
        let mut names: Vec<String> = (symbol_table(&image).into_iter())
            .map(|symbol| symbol.name)
            .filter(|name| matches!(name.as_str(), "_anchor" | "_puts" | "_main"))
            .collect();
        names.sort();
        names
    };
    let edit = |calls: &str, value: u32| {
        p.compile(
            "edit",
            &format!(
                ".text\n.globl _main\n_main: {calls}mov w0,#{value}\nret\n\
                 _helper: b _puts\n.subsections_via_symbols\n"
            ),
        );
    };
    edit("bl _anchor\nbl _helper\n", 1);
    p.ok(&flags, false);
    assert_eq!(names(false), ["_anchor", "_main", "_puts"]);
    // `_anchor`, in the unchanged object, loses its only caller; then
    // `_helper` does, and with it the only use of `_puts`.
    for (calls, stale) in [("bl _helper\n", "_anchor"), ("", "_puts")] {
        edit(calls, 2);
        let log = p.ok(&flags, false);
        assert!(log.contains(&format!("{stale} is no longer reached")), "{log}");
        p.ok(&flags, true);
        assert_eq!(names(false), names(true), "{log}");
        assert!(!names(false).iter().any(|name| name == stale), "{log}");
    }
    // Dead code that holds nothing outside costs only bytes: still a patch.
    edit("", 3);
    let log = p.ok(&flags, false);
    assert!(log.contains("patch-link:"), "{log}");
}

/// The record leaves out an object's references to its own names. A name
/// an edit stops calling that its own object still calls stays reached: the
/// patch places that object too, to tell, and keeps the name as a fresh
/// link does.
#[test]
fn dead_strip_patches_keep_names_their_own_object_still_reaches() {
    let sdk = bald_test_support_macho::macho::Sdk::stand_in();
    let flags = ["-dead_strip", "-L", sdk.lib_dir(), "-lSystem"];
    let p = Project::new();
    p.compile(
        "ballast",
        ".text\n.globl _anchor,_keeper\n_anchor: ret\n_keeper: bl _anchor\nret\n.subsections_via_symbols\n",
    );
    let edit = |calls: &str, value: u32| {
        let source = format!(".text\n.globl _main\n_main: {calls}mov w0,#{value}\nret\n.subsections_via_symbols\n");
        p.compile("edit", &source);
    };
    let anchors = |fresh: bool| {
        let image = std::fs::read(p.dir().join(if fresh { "fresh" } else { "out" })).unwrap();
        symbol_table(&image).into_iter().filter(|symbol| symbol.name == "_anchor").count()
    };
    edit("bl _anchor\nbl _keeper\n", 1);
    p.ok(&flags, false);
    edit("bl _keeper\n", 2);
    let log = p.ok(&flags, false);
    assert!(log.contains("patch-link:") && !log.contains("no longer reached"), "{log}");
    p.ok(&flags, true);
    assert_eq!((anchors(false), anchors(true)), (1, 1), "{log}");
}

/// The assembler's and rustc's names for a vtable (`l_vtable`) change with any
/// edit, so a patch finds one by its contents. Those of two vtables are often
/// equal but for the functions they point at: a dead one is not the live one,
/// and what only its methods import is not needed.
#[test]
fn a_dead_table_of_functions_is_not_taken_for_a_live_one() {
    let sdk = bald_test_support_macho::macho::Sdk::stand_in();
    let flags = ["-dead_strip", "-L", sdk.lib_dir(), "-lSystem"];
    let p = Project::new();
    let edit = |table: &str, body: &str| {
        p.compile(
            "edit",
            &format!(
                ".text\n.globl _main\n_main: {body}adrp x8,{table}@PAGE\nadd x8,x8,{table}@PAGEOFF\nret\n\
                 _used: mov w0,#7\nret\n_unused: b _puts\n\
                 .section __DATA,__const\n.p2align 3\nl_live: .quad _used\n.quad 8\n\
                 .p2align 3\nl_dead: .quad _unused\n.quad 8\n.subsections_via_symbols\n"
            ),
        );
    };
    let names = |fresh: bool| -> Vec<String> {
        let image = std::fs::read(p.dir().join(if fresh { "fresh" } else { "out" })).unwrap();
        let wanted = ["_main", "_used", "_unused", "_puts"];
        let mut names: Vec<_> =
            symbol_table(&image).into_iter().map(|s| s.name).filter(|name| wanted.contains(&&**name)).collect();
        names.sort();
        names
    };
    edit("l_live", "");
    p.ok(&flags, false);
    for (table, body, patches) in [
        ("l_live", "mov w0,#1\n", true),
        ("l_live", "mov w0,#2\nadd w0,w0,#1\n", true),
        // Now the other table is the live one, and `_puts` is imported.
        ("l_dead", "mov w0,#3\n", true),
        ("l_dead", "", true),
        // Nothing needs `_puts` any more.
        ("l_live", "", false),
        ("l_live", "mov w0,#4\n", true),
    ] {
        edit(table, body);
        let log = p.ok(&flags, false);
        assert_eq!(log.contains("patch-link:"), patches, "{table} {body}: {log}");
        p.ok(&flags, true);
        assert_eq!(names(false).contains(&"_puts".into()), names(true).contains(&"_puts".into()), "{log}");
        assert!(names(true).iter().all(|name| names(false).contains(name)), "{log}");
    }
}

/// A function no longer called may stay in the image as dead bytes. So may
/// what it refers to by a local name, which nothing outside can see.
#[test]
fn dead_code_may_keep_the_local_definitions_it_refers_to() {
    let sdk = bald_test_support_macho::macho::Sdk::stand_in();
    let flags = ["-dead_strip", "-L", sdk.lib_dir(), "-lSystem"];
    let p = Project::new();
    let edit = |body: &str| {
        p.compile(
            "edit",
            &format!(
                ".text\n.globl _main\n_main: {body}ret\n_helper: b _inner\n_inner: mov w0,#5\nret\n\
                 .subsections_via_symbols\n"
            ),
        );
    };
    let code = |fresh: bool| p.value(fresh, "_main").unwrap();
    edit("bl _helper\n");
    p.ok(&flags, false);
    for body in ["mov w0,#1\n", "mov w0,#2\nnop\n", "bl _helper\nnop\n"] {
        edit(body);
        let log = p.ok(&flags, false);
        assert!(log.contains("patch-link:"), "{body}: {log}");
        p.ok(&flags, true);
        if !body.starts_with("bl") {
            assert_eq!(code(false), code(true), "{body}: {log}");
        }
    }
    assert!(p.value(false, "_inner").is_some());
}

/// A patch replays the cached link's warnings. An edit that brings a new one
/// (an object built for a newer OS than the target) must reach a full link,
/// which reports it, and with `-fatal_warnings` fails, as a fresh link does.
#[test]
fn patches_do_not_hide_warnings_a_changed_object_brings() {
    let sdk = bald_test_support_macho::macho::Sdk::stand_in();
    let flags = ["-fatal_warnings", "-L", sdk.lib_dir(), "-lSystem"];
    let p = Project::new();
    let source = ".text\n.globl _main\n_main: mov w0,#1\nret\n.subsections_via_symbols\n";
    p.compile("edit", source);
    p.ok(&flags, false);
    bald_test_support_incremental::compile_asm(p.dir(), "arm64-apple-macos14", "edit", source);
    let output = p.link(&flags, false);
    let log = String::from_utf8_lossy(&output.stderr);
    assert!(!output.status.success(), "{log}");
    assert!(log.contains("newer than target minimum"), "{log}");
}

/// Nor does it repeat one that the edit put right, or that it reads the
/// command line for itself.
#[test]
fn relinks_report_each_warning_that_still_holds_once() {
    let warnings =
        |log: &str| log.lines().filter(|line| line.contains("warning: ")).map(str::to_owned).collect::<Vec<_>>();
    let without = ".text\n.globl _f\n_f: mov w0,#1\nret\n.subsections_via_symbols\n";
    let with = ".text\n.globl _f\n_f: mov w0,#2\nret\n.globl _base\n_base: mov w0,#3\nret\n.subsections_via_symbols\n";
    for (options, before, after) in [
        (["-alias", "_base", "_alias"].as_slice(), "undefined base symbol", 0),
        (&["-rpath", "/a", "-rpath", "/a"], "duplicate -rpath", 1),
    ] {
        let p = Project::new();
        let flags = [DYLIB, options].concat();
        p.compile("edit", without);
        for _ in 0..2 {
            let log = p.ok(&flags, false);
            assert!(matches!(&warnings(&log)[..], [only] if only.contains(before)), "{log}");
        }
        p.compile("edit", with);
        let log = p.ok(&flags, false);
        assert_eq!(warnings(&log).len(), after, "{log}");
        assert_eq!(warnings(&log), warnings(&p.ok(&flags, true)));
        assert_eq!(p.value(false, "_alias").is_some(), p.value(true, "_alias").is_some());
    }
}

/// The same holds for an archive member. One whose oldest system changes
/// but is no newer than the target brings no warning, and is patched.
#[test]
fn members_for_another_system_are_patched_unless_a_full_link_would_warn() {
    let sdk = bald_test_support_macho::macho::Sdk::stand_in();
    let flags = [
        "-platform_version",
        "macos",
        "13.0",
        "13.0",
        "-fatal_warnings",
        "-L",
        sdk.lib_dir(),
        "-L.",
        "-lmember",
        "-lSystem",
    ];
    let p = Project::new();
    p.compile("edit", ".text\n.globl _main\n_main: bl _member\nret\n.subsections_via_symbols\n");
    let member = |system: &str, value: u32| {
        let source = format!(".text\n.globl _member\n_member: mov w0,#{value}\nret\n.subsections_via_symbols\n");
        bald_test_support_incremental::compile_asm(p.dir(), system, "member", &source);
        let archive = p.dir().join("libmember.a");
        let _ = std::fs::remove_file(&archive);
        llvm_tool("llvm-ar").arg("rcs").arg(&archive).arg(p.dir().join("member.o")).checked_output();
    };
    member("arm64-apple-macos12", 1);
    p.ok(&flags, false);
    for (system, value) in [("arm64-apple-macos13", 2), ("arm64-apple-macos11", 3)] {
        member(system, value);
        let log = p.ok(&flags, false);
        assert!(log.contains("patch-link:"), "{system}: {log}");
    }
    member("arm64-apple-macos14", 4);
    let output = p.link(&flags, false);
    let log = String::from_utf8_lossy(&output.stderr);
    assert!(!output.status.success() && log.contains("newer than target minimum"), "{log}");
}

#[test]
fn references_from_dead_atoms_of_unchanged_objects_keep_nothing_alive() {
    // The unchanged object's only reference to `_w` is in a function
    // -dead_strip removes: once the edited object stops calling `_w`, a
    // fresh link strips it, and so must the patched image.
    let p = Project::new();
    p.compile("ballast", ".text\n.globl _anchor\n_anchor: bl _ea\nret\n.space 65536\n.globl _deadfn\n_deadfn: bl _w\nret\n.subsections_via_symbols\n");
    let flags = [DYLIB, &["-dead_strip", "-exported_symbol", "_anchor"]].concat();
    p.compile("edit", ".text\n.globl _ea\n_ea: bl _w\nret\n.globl _w\n_w: ret\n.subsections_via_symbols\n");
    p.ok(&flags, false);
    assert!(p.value(false, "_w").is_some());
    p.compile("edit", ".text\n.globl _ea\n_ea: ret\n.globl _w\n_w: ret\n.subsections_via_symbols\n");
    let log = p.ok(&flags, false);
    p.ok(&flags, true);
    assert_eq!(p.value(true, "_w"), None);
    assert_eq!(p.value(false, "_w"), None, "{log}");
}
