#![cfg(unix)]

use bald_test_support_drivers::command_in;
use bald_test_support_host_tools::skip_unless;
use bald_test_support_macho::image::section;
use bald_test_support_macho::macho::have_arm64_clang;
use std::path::Path;
use std::process::Output;

struct Project(tempfile::TempDir);

fn success(output: Output) -> Output {
    assert!(output.status.success(), "{}", String::from_utf8_lossy(&output.stderr));
    output
}

impl Project {
    fn new() -> Self {
        let temp = tempfile::tempdir().unwrap();
        std::fs::create_dir(temp.path().join("fresh")).unwrap();
        Self(temp)
    }

    fn path(&self) -> &Path {
        self.0.path()
    }

    fn compile(&self, name: &str, arch: &str, source: &str) {
        std::fs::write(self.path().join(format!("{name}.s")), source).unwrap();
        success(
            command_in("clang", self.path())
                .args([
                    "-target",
                    &format!("{arch}-apple-macos11"),
                    "-c",
                    &format!("{name}.s"),
                    "-o",
                    &format!("{name}.o"),
                ])
                .output()
                .unwrap(),
        );
    }

    fn archive(&self) {
        success(command_in("llvm-ar", self.path()).args(["rcs", "libunused.a", "unused.o"]).output().unwrap());
    }

    fn dylib(&self, object: &str, name: &str, install: &str) {
        success(self.link(&[object, "-install_name", install, "-o", name], false, true));
    }

    fn link(&self, args: &[&str], incremental: bool, fresh: bool) -> Output {
        bald_test_support_incremental::macho_library(self.path(), "/test/selection.dylib", args, incremental, fresh)
    }

    fn agrees(&self, args: &[&str], incremental: bool) -> String {
        let output = success(self.link(args, incremental, false));
        success(self.link(args, incremental, true));
        assert!(
            std::fs::read(self.path().join("out")).unwrap() == std::fs::read(self.path().join("fresh/out")).unwrap(),
            "cached output differs from a scratch link: {}",
            String::from_utf8_lossy(&output.stderr)
        );
        String::from_utf8(output.stderr).unwrap()
    }
}

#[test]
fn unused_archive_members_can_become_objc_roots() {
    skip_unless!(have_arm64_clang());
    for incremental in [false, true] {
        let t = Project::new();
        t.compile("anchor", "arm64", ".text\n.globl _anchor\n_anchor: ret\n");
        for section in ["__data", "__objc_classlist", "__data"] {
            t.compile("unused", "arm64", &format!(".section __DATA,{section}\n.globl _unused\n_unused: .quad 42\n"));
            t.archive();
            t.agrees(&["anchor.o", "libunused.a", "-ObjC"], incremental);
        }
    }
}

#[test]
fn unused_archive_members_can_change_autolink_libraries() {
    skip_unless!(have_arm64_clang());
    for incremental in [false, true] {
        let t = Project::new();
        t.compile("anchor", "arm64", ".text\n.globl _anchor\n_anchor: b _value\n");
        t.compile("provider", "arm64", ".text\n.globl _value\n_value: ret\n");
        for library in ["old", "new"] {
            t.dylib("provider.o", &format!("lib{library}.dylib"), &format!("/test/{library}.dylib"));
        }
        for library in ["old", "new", "old"] {
            t.compile(
                "unused",
                "arm64",
                &format!(".text\n.globl _unused\n_unused: ret\n.linker_option \"-l{library}\"\n"),
            );
            t.archive();
            t.agrees(&["anchor.o", "libunused.a", "-L."], incremental);
        }
    }
}

#[test]
fn foreign_loose_objects_can_become_native_inputs() {
    skip_unless!(have_arm64_clang());
    for incremental in [false, true] {
        let t = Project::new();
        t.compile("anchor", "arm64", ".text\n.globl _anchor\n_anchor: ret\n");
        for arch in ["x86_64", "arm64", "x86_64"] {
            t.compile("unused", arch, ".data\n.globl _unused\n_unused: .quad 42\n");
            t.agrees(&["anchor.o", "unused.o"], incremental);
        }
    }
}

#[test]
fn linked_objects_can_change_autolink_libraries() {
    let Some(t) = have_arm64_clang().then(Project::new) else { return };
    t.compile("provider", "arm64", ".text\n.globl _value\n_value: ret\n");
    for library in ["old", "new"] {
        t.dylib("provider.o", &format!("lib{library}.dylib"), &format!("/test/{library}.dylib"));
    }
    for library in ["old", "new", "old"] {
        t.compile(
            "anchor",
            "arm64",
            &format!(".text\n.globl _anchor\n_anchor: b _value\n.linker_option \"-l{library}\"\n"),
        );
        t.agrees(&["anchor.o", "-L."], true);
    }
}

#[test]
fn new_calls_prefer_unchanged_archive_members_over_dylibs() {
    skip_unless!(have_arm64_clang());
    for kind in ["regular", "thin", "autolink"] {
        let t = Project::new();
        t.compile("provider", "arm64", ".text\n.globl _value,_keep\n_value: ret\n_keep: ret\n");
        t.dylib("provider.o", "libprovider.dylib", t.path().join("libprovider.dylib").to_str().unwrap());
        t.compile("unused", "arm64", ".text\n.globl _value\n_value: mov w0, #42\nret\n");
        if kind == "thin" {
            success(command_in("llvm-ar", t.path()).args(["rcsT", "libunused.a", "unused.o"]).output().unwrap());
        } else {
            t.archive();
        }
        for call in ["nop", "bl _value"] {
            let autolink = if kind == "autolink" { ".linker_option \"-lunused\"\n" } else { "" };
            t.compile("anchor", "arm64", &format!(".text\n.globl _anchor\n_anchor: bl _keep\n{call}\nret\n{autolink}"));
            let archive = if kind == "autolink" { "-L." } else { "libunused.a" };
            t.agrees(&["anchor.o", archive, "libprovider.dylib"], true);
        }
    }
}

#[test]
fn added_cfstring_archive_members_are_forced_roots() {
    let Some(t) = have_arm64_clang().then(Project::new) else { return };
    t.compile("anchor", "arm64", ".text\n.globl _anchor\n_anchor: ret\n");
    t.compile("unused", "arm64", ".text\n.globl _unused\n_unused: ret\n");
    t.archive();
    t.agrees(&["anchor.o", "libunused.a", "-ObjC"], true);
    t.compile("extra", "arm64", ".section __DATA,__cfstring\n.globl _constant\n_constant: .quad 0,0,0,0\n");
    success(command_in("llvm-ar", t.path()).args(["rcs", "libunused.a", "extra.o"]).output().unwrap());
    t.agrees(&["anchor.o", "libunused.a", "-ObjC"], true);
}

#[test]
fn removing_an_unused_autolink_member_does_not_keep_its_library() {
    let Some(t) = have_arm64_clang().then(Project::new) else { return };
    t.compile("provider", "arm64", ".text\n.globl _value\n_value: ret\n");
    success(t.link(&["provider.o", "-install_name", "/test/old.dylib", "-o", "libold.dylib"], false, true));
    t.compile("anchor", "arm64", ".text\n.globl _anchor\n_anchor: b _value\n");
    t.compile("unused", "arm64", ".text\n.globl _unused\n_unused: ret\n.linker_option \"-lold\"\n");
    t.archive();
    t.agrees(&["anchor.o", "libunused.a", "-L."], true);
    success(command_in("llvm-ar", t.path()).args(["d", "libunused.a", "unused.o"]).output().unwrap());
    for fresh in [false, true] {
        let output = t.link(&["anchor.o", "libunused.a", "-L."], true, fresh);
        assert!(!output.status.success(), "a removed autolink still supplied _value");
        assert!(String::from_utf8_lossy(&output.stderr).contains("_value"));
    }
}

#[test]
fn body_edits_with_unchanged_loading_facts_keep_fast_paths() {
    skip_unless!(have_arm64_clang());
    for incremental in [false, true] {
        let t = Project::new();
        for value in [42, 43, 44] {
            t.compile("anchor", "arm64", &format!(".text\n.globl _anchor\n_anchor: mov w0, #{value}\nret\n"));
            t.compile("unused", "arm64", &format!(".text\n.globl _unused\n_unused: mov w0, #{value}\nret\n"));
            t.archive();
            let output = success(t.link(&["anchor.o", "libunused.a"], incremental, false));
            success(t.link(&["anchor.o", "libunused.a"], incremental, true));
            let text = |name: &str| {
                let bytes = std::fs::read(t.path().join(name)).unwrap();
                let s = section(&bytes, "__text").unwrap();
                bytes[s.file_offset as usize..][..s.size as usize].to_vec()
            };
            // Incremental LINKEDIT retains its existing debug-map slots.
            assert_eq!(text("out"), text("fresh/out"));
            let stats = String::from_utf8_lossy(&output.stderr);
            if value != 42 {
                assert!(stats.contains("patch-link"), "{stats}");
            }
            let output = success(t.link(&["anchor.o", "libunused.a"], incremental, false));
            assert!(String::from_utf8_lossy(&output.stderr).contains("null-link"));
        }
    }
}

#[test]
fn moving_a_thin_archive_rechecks_its_relative_members() {
    skip_unless!(have_arm64_clang());
    for incremental in [false, true] {
        let t = Project::new();
        t.compile("anchor", "arm64", ".text\n.globl _anchor\n_anchor: b _value\n");
        for (dir, value) in [("old", 42), ("new", 43)] {
            std::fs::create_dir(t.path().join(dir)).unwrap();
            t.compile(
                &format!("{dir}/member"),
                "arm64",
                &format!(".text\n.globl _value\n_value: mov w0, #{value}\nret\n"),
            );
            success(
                command_in("llvm-ar", t.path().join(dir)).args(["rcsT", "libthin.a", "member.o"]).output().unwrap(),
            );
        }
        assert_eq!(
            std::fs::read(t.path().join("old/libthin.a")).unwrap(),
            std::fs::read(t.path().join("new/libthin.a")).unwrap()
        );
        for archive in ["old/libthin.a", "new/libthin.a", "old/libthin.a"] {
            t.agrees(&["anchor.o", archive], incremental);
        }
    }
}

#[test]
fn unused_member_proofs_follow_each_accepted_generation() {
    let Some(t) = have_arm64_clang().then(Project::new) else { return };
    t.compile("provider", "arm64", ".text\n.globl _value,_keep\n_value: ret\n_keep: ret\n");
    t.dylib("provider.o", "libprovider.dylib", "/test/provider.dylib");
    let args = ["anchor.o", "libunused.a", "libprovider.dylib"];
    for (step, name, call) in
        [(0, "_value", "nop"), (1, "_unused", "nop"), (2, "_unused", "bl _value"), (3, "_value", "bl _value")]
    {
        t.compile("anchor", "arm64", &format!(".text\n.globl _anchor\n_anchor: bl _keep\n{call}\nret\n.space 32768\n"));
        t.compile("unused", "arm64", &format!(".text\n.globl {name}\n{name}: mov w0,#42\nret\n"));
        t.archive();
        let output = success(t.link(&args, true, false));
        let log = String::from_utf8_lossy(&output.stderr);
        if step == 1 || step == 2 {
            assert!(log.contains("patch-link"), "step={step}: {log}");
        }
        if step == 3 {
            success(t.link(&args, true, true));
            for image in ["fresh/out", "out"] {
                let symbols =
                    success(command_in("llvm-nm", t.path()).args(["--defined-only", image]).output().unwrap());
                assert!(
                    String::from_utf8_lossy(&symbols.stdout).contains(" _value"),
                    "{image} skipped the current archive provider: {log}"
                );
            }
        }
    }
}

/// A member the link left out that starts defining a name the link requires
/// but nothing defined (an `-alias` target, an exported name under
/// `-undefined dynamic_lookup`) is selected by a full link; a patch kept the
/// old image without it.
#[test]
fn unused_archive_members_can_start_defining_required_names() {
    skip_unless!(have_arm64_clang());
    for flags in
        [&["-alias", "_unused", "_alias"][..], &["-exported_symbol", "_unused", "-undefined", "dynamic_lookup"]]
    {
        let t = Project::new();
        t.compile("anchor", "arm64", ".text\n.globl _anchor\n_anchor: ret\n");
        for data in
            [".globl _other\n_other: .quad 1\n", ".globl _other\n_other: .quad 1\n.globl _unused\n_unused: .quad 42\n"]
        {
            t.compile("unused", "arm64", &format!(".data\n{data}"));
            t.archive();
            let mut args = vec!["anchor.o", "libunused.a"];
            args.extend(flags);
            t.agrees(&args, true);
        }
    }
}

/// A weak copy that loses to an earlier object's may share its atom with
/// other names: an alt_entry, or anything in a section without
/// `.subsections_via_symbols`. The full link keeps such an atom; a patch
/// dropped it with every name in it, and references to them became zero.
#[test]
fn losing_weak_copies_keep_atoms_other_names_share() {
    skip_unless!(have_arm64_clang());
    let weak = ".text\n.globl _f\n.weak_definition _f\n.p2align 2\n_f:\n  mov w0, #1\n  ret\n";
    for (subsections, alt) in [("", ""), (".subsections_via_symbols\n", ".alt_entry _g\n")] {
        let t = Project::new();
        t.compile("first", "arm64", &format!("{weak}.subsections_via_symbols\n"));
        for extra in ["", ".globl _k\n_k:\n  bl _g\n  ret\n.data\n.globl _p\n_p: .quad _g\n"] {
            t.compile(
                "second",
                "arm64",
                &format!("{weak}.globl _g\n{alt}_g:\n  mov w0, #3\n  ret\n{extra}{subsections}"),
            );
            t.agrees(&["first.o", "second.o"], true);
        }
    }
}

/// An alias takes its target's weakness. A patch to an object calling a weak
/// target held elsewhere rebuilt the alias's export as strong.
#[test]
fn aliases_of_weak_definitions_stay_weak_across_patches() {
    skip_unless!(have_arm64_clang());
    for directive in [".weak_definition", ".weak_def_can_be_hidden"] {
        let t = Project::new();
        t.compile(
            "target",
            "arm64",
            &format!(".text\n.globl _f\n{directive} _f\n_f:\n  ret\n.subsections_via_symbols\n"),
        );
        for calls in ["  bl _f\n", "  bl _f\n  bl _f\n"] {
            t.compile("caller", "arm64", &format!(".text\n.globl _h\n_h:\n{calls}  ret\n.subsections_via_symbols\n"));
            t.agrees(&["target.o", "caller.o", "-alias", "_f", "_al"], true);
        }
    }
}

/// An export list keeps an auto-hidden weak definition global, as ld64 does.
/// A patch that made one auto-hidden dropped its export.
#[test]
fn listed_exports_survive_becoming_auto_hidden() {
    skip_unless!(have_arm64_clang());
    let t = Project::new();
    std::fs::write(t.path().join("exports.txt"), "_d\n_g\n").unwrap();
    for hide in ["", ".weak_def_can_be_hidden _d\n"] {
        t.compile(
            "data",
            "arm64",
            &format!(
                ".text\n.globl _g\n_g:\n  adrp x0, _d@GOTPAGE\n  ldr x0, [x0, _d@GOTPAGEOFF]\n  ret\n\
                 .const_data\n.p2align 3\n.globl _d\n{hide}_d: .quad 42\n.subsections_via_symbols\n"
            ),
        );
        t.agrees(&["data.o", "-exported_symbols_list", "exports.txt"], true);
    }
}
