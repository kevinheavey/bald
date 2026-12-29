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

/// Any Objective-C file has an `__objc_imageinfo`, and a Swift one sections
/// of its own: neither says whether `-ObjC` loaded the member before.
#[test]
fn unused_objc_and_swift_members_can_become_roots() {
    skip_unless!(have_arm64_clang());
    let info = ".section __DATA,__objc_imageinfo,regular,no_dead_strip\n.long 0,64\n";
    let sections = ["__DATA,__objc_catlist", "__DATA,__objc_classlist", "__TEXT,__swift5_types"];
    for (incremental, section) in [false, true].into_iter().flat_map(|i| sections.map(|section| (i, section))) {
        for new_member in [false, true] {
            let t = Project::new();
            t.compile("anchor", "arm64", ".text\n.globl _anchor\n_anchor: ret\n");
            let ordinary = format!("{info}.data\n.globl _unused\n_unused: .quad 42\n");
            t.compile("unused", "arm64", &ordinary);
            t.archive();
            t.agrees(&["anchor.o", "libunused.a", "-ObjC"], incremental);
            let name = if new_member { "extra" } else { "unused" };
            let info = if new_member { "" } else { info };
            t.compile(name, "arm64", &format!("{info}.section {section}\n.globl _{name}\n_{name}: .quad 42\n"));
            let member = format!("{name}.o");
            success(command_in("llvm-ar", t.path()).args(["rcs", "libunused.a", &member]).output().unwrap());
            t.agrees(&["anchor.o", "libunused.a", "-ObjC"], incremental);
        }
    }
}

#[test]
fn loaded_archive_members_can_change_autolink_libraries() {
    skip_unless!(have_arm64_clang());
    for incremental in [false, true] {
        let t = Project::new();
        t.compile("anchor", "arm64", ".text\n.globl _anchor\n_anchor: bl _unused\nb _value\n");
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
fn removing_a_members_autolink_option_does_not_keep_its_library() {
    let Some(t) = have_arm64_clang().then(Project::new) else { return };
    t.compile("provider", "arm64", ".text\n.globl _value\n_value: ret\n");
    success(t.link(&["provider.o", "-install_name", "/test/old.dylib", "-o", "libold.dylib"], false, true));
    t.compile("anchor", "arm64", ".text\n.globl _anchor\n_anchor: bl _unused\nb _value\n");
    t.compile("unused", "arm64", ".text\n.globl _unused\n_unused: ret\n.linker_option \"-lold\"\n");
    t.archive();
    t.agrees(&["anchor.o", "libunused.a", "-L."], true);
    t.compile("unused", "arm64", ".text\n.globl _unused\n_unused: ret\n");
    t.archive();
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

/// A new reference to a name a later object defines loads an earlier archive's
/// member that defines it too, whose definition then wins or is a duplicate.
/// A patch bound the reference to the later object's without a word.
#[test]
fn new_references_select_members_ahead_of_the_definition() {
    skip_unless!(have_arm64_clang());
    for weak in [".weak_def_can_be_hidden _value\n", ""] {
        for (archive_first, inputs) in
            [(true, ["anchor.o", "libunused.a", "holder.o"]), (false, ["anchor.o", "holder.o", "libunused.a"])]
        {
            let t = Project::new();
            t.compile("holder", "arm64", &format!(".text\n.globl _value\n{weak}_value: mov w0, #1\nret\n"));
            t.compile("unused", "arm64", ".text\n.globl _value\n_value: mov w0, #2\nret\n");
            t.archive();
            for call in ["nop", "bl _value"] {
                let anchor = format!(".text\n.globl _anchor\n_anchor: nop\n{call}\nret\n.space 32768\n");
                t.compile("anchor", "arm64", &anchor);
                if call != "nop" && archive_first && weak.is_empty() {
                    for fresh in [true, false] {
                        let output = t.link(&inputs, true, fresh);
                        let log = String::from_utf8_lossy(&output.stderr);
                        assert!(!output.status.success() && log.contains("duplicate symbol"), "fresh={fresh}: {log}");
                    }
                    continue;
                }
                let log = t.agrees(&inputs, true);
                if call != "nop" && !archive_first {
                    assert!(log.contains("patch-link"), "{log}");
                }
            }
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

/// No atom lands in a `-sectcreate` section, so a patch that re-placed
/// atoms took its cursor, 0, as its size and emptied it.
#[test]
fn created_sections_keep_their_contents_across_patches() {
    skip_unless!(have_arm64_clang());
    let t = Project::new();
    std::fs::write(t.path().join("blob.bin"), "hello-blob").unwrap();
    for data in [".quad 1", ".quad 1, 2"] {
        t.compile(
            "keep",
            "arm64",
            &format!(
                ".text\n.globl _f\n_f:\n  ret\n.section __DATA,__keep,regular,no_dead_strip\n\
                 .p2align 3\nlkeep:\n  {data}\n.subsections_via_symbols\n"
            ),
        );
        success(t.link(&["-sectcreate", "__DATA", "__blob", "blob.bin", "keep.o"], true, false));
        let bytes = std::fs::read(t.path().join("out")).unwrap();
        let blob = section(&bytes, "__blob").unwrap();
        let at = blob.file_offset as usize;
        assert_eq!(&bytes[at..at + blob.size as usize], b"hello-blob", "{data}");
    }
}

/// A patch to an image without `__unwind_info` dropped the frames a changed
/// object brought, so nothing could unwind through them.
#[test]
fn first_unwind_entries_are_not_dropped_by_patches() {
    skip_unless!(have_arm64_clang());
    let t = Project::new();
    let frame = ".cfi_startproc\n  stp x29, x30, [sp, #-16]!\n  mov x29, sp\n  .cfi_def_cfa w29, 16\n\
                 .cfi_offset w30, -8\n  .cfi_offset w29, -16\n  mov w0, #1\n  ldp x29, x30, [sp], #16\n\
                 ret\n  .cfi_endproc\n";
    for body in ["  mov w0, #1\n  ret\n", frame] {
        t.compile(
            "frames",
            "arm64",
            &format!(".text\n.globl _f\n.p2align 2\n_f:\n{body}.globl _g\n.p2align 2\n_g:\n  bl _f\n  ret\n.subsections_via_symbols\n"),
        );
        t.agrees(&["frames.o"], true);
    }
}

/// The old unwind table's end was implied by its sentinel. Entries a patch
/// appended past it left the functions between without an encoding-0
/// entry, so they took the previous function's frame encoding.
#[test]
fn unwind_entries_appended_past_the_old_end_leave_gaps_empty() {
    skip_unless!(have_arm64_clang());
    let t = Project::new();
    let frame = |body: &str| {
        format!(
            ".cfi_startproc\n  stp x29, x30, [sp, #-16]!\n  mov x29, sp\n  .cfi_def_cfa w29, 16\n\
             .cfi_offset w30, -8\n  .cfi_offset w29, -16\n{body}  ldp x29, x30, [sp], #16\n  ret\n  .cfi_endproc\n"
        )
    };
    t.compile(
        "leaf",
        "arm64",
        &format!(".text\n.globl _f\n.p2align 2\n_f:\n{}.globl _g\n.p2align 2\n_g:\n  mov w0, #3\n  ret\n.subsections_via_symbols\n", frame("  bl _g\n")),
    );
    for body in ["  bl _f\n  ret\n".to_owned(), frame("  bl _f\n  .rept 64\n  nop\n  .endr\n")] {
        t.compile("grow", "arm64", &format!(".text\n.globl _h\n.p2align 2\n_h:\n{body}.subsections_via_symbols\n"));
        success(t.link(&["grow.o", "leaf.o"], true, false));
        // `_g`, a leaf, has no frame: no entry before it may cover it.
        let out = t.path().join("out");
        let symbols = success(command_in("llvm-nm", t.path()).arg(&out).output().unwrap()).stdout;
        let symbols = String::from_utf8(symbols).unwrap();
        let g = symbols.lines().find(|line| line.ends_with(" _g")).unwrap();
        let g = u64::from_str_radix(g.split_whitespace().next().unwrap(), 16).unwrap();
        let unwind = success(
            command_in("llvm-objdump", t.path()).args(["--macho", "--unwind-info"]).arg(&out).output().unwrap(),
        );
        let unwind = String::from_utf8(unwind.stdout).unwrap();
        let offsets = |marker: &str| -> Vec<(u64, Option<u32>)> {
            (unwind.lines())
                .filter_map(|line| {
                    let rest = line.trim().split_once(marker)?.1;
                    let offset = u64::from_str_radix(&rest[..8], 16).ok()?;
                    let encoding =
                        rest.split_once("encoding=0x").and_then(|(_, e)| u32::from_str_radix(e.trim(), 16).ok());
                    Some((offset, encoding))
                })
                .collect()
        };
        // The last top-level index is the end sentinel: nothing past it unwinds.
        let end = offsets("]: function offset=0x")
            .into_iter()
            .filter(|(_, encoding)| encoding.is_none())
            .map(|(offset, _)| offset)
            .max()
            .unwrap();
        let covering = (offsets("]: function offset=0x").into_iter())
            .filter_map(|(offset, encoding)| Some((offset, encoding?)))
            .filter(|&(offset, _)| offset <= g)
            .max_by_key(|&(offset, _)| offset);
        assert!(g >= end || covering.is_none_or(|(_, encoding)| encoding == 0), "_g at {g:#x}:\n{unwind}");
    }
}

/// A function that starts before the old table's end and grows past it
/// keeps its own encoding across that end. The patch marked the old end
/// with an encoding-0 entry even inside it, so unwinding from its later
/// instructions, such as a call that throws, found no frame.
#[test]
fn functions_growing_past_the_old_unwind_end_keep_their_encoding() {
    skip_unless!(have_arm64_clang());
    let t = Project::new();
    let frame = |body: &str| {
        format!(
            ".text\n.globl _h\n.p2align 2\n_h:\n.cfi_startproc\n  stp x29, x30, [sp, #-16]!\n  mov x29, sp\n\
             .cfi_def_cfa w29, 16\n  .cfi_offset w30, -8\n  .cfi_offset w29, -16\n{body}  ldp x29, x30, [sp], #16\n\
             ret\n  .cfi_endproc\n.subsections_via_symbols\n"
        )
    };
    t.compile("lead", "arm64", ".text\n.globl _main\n.p2align 2\n_main:\n  b _h\n.subsections_via_symbols\n");
    for nops in [1, 64] {
        t.compile("grow", "arm64", &frame(&format!("  .rept {nops}\n  nop\n  .endr\n")));
        success(t.link(&["lead.o", "grow.o"], true, false));
    }
    let out = t.path().join("out");
    let symbols = success(command_in("llvm-nm", t.path()).arg(&out).output().unwrap()).stdout;
    let symbols = String::from_utf8(symbols).unwrap();
    let h = symbols.lines().find(|line| line.ends_with(" _h")).unwrap();
    // A dylib: function offsets are addresses.
    let h = u64::from_str_radix(h.split_whitespace().next().unwrap(), 16).unwrap();
    let unwind =
        success(command_in("llvm-objdump", t.path()).args(["--macho", "--unwind-info"]).arg(&out).output().unwrap());
    let unwind = String::from_utf8(unwind.stdout).unwrap();
    // The grown body is 70 instructions: no entry inside it may end its frame.
    let entries = (unwind.lines()).filter_map(|line| {
        let rest = line.trim().split_once("]: function offset=0x")?.1;
        let offset = u64::from_str_radix(&rest[..8], 16).ok()?;
        let encoding = rest.split_once("encoding=0x").and_then(|(_, e)| u32::from_str_radix(e.trim(), 16).ok())?;
        Some((offset, encoding))
    });
    let entries: Vec<(u64, u32)> = entries.collect();
    assert!(entries.iter().any(|&(offset, encoding)| offset == h && encoding != 0), "_h at {h:#x}:\n{unwind}");
    let inside = entries.iter().filter(|&&(offset, _)| offset > h && offset < h + 70 * 4);
    assert!(inside.clone().all(|&(_, encoding)| encoding != 0), "_h at {h:#x}:\n{unwind}");
}

/// A weak name dead in the image has no recorded winner. A patch that made
/// it live elected the changed object's copy over an earlier unchanged one.
#[test]
fn weak_copies_dead_in_the_image_follow_link_order() {
    skip_unless!(have_arm64_clang());
    let t = Project::new();
    let weak = |value: u32| format!(".globl _w\n.weak_def_can_be_hidden _w\n_w:\n  mov w0, #{value}\n  ret\n");
    t.compile("first", "arm64", &format!(".text\n.globl _main\n_main:\n  ret\n{}.subsections_via_symbols\n", weak(1)));
    for keep in ["", ".no_dead_strip _g\n"] {
        t.compile(
            "second",
            "arm64",
            &format!(".text\n{}.globl _g\n_g:\n  bl _w\n  ret\n{keep}.subsections_via_symbols\n", weak(2)),
        );
        t.agrees(&["first.o", "second.o", "-dead_strip", "-exported_symbol", "_main"], true);
    }
}

/// Write `umbrella.tbd`, which re-exports a public library that defines
/// `_value` and that it holds itself.
fn umbrella(t: &Project) {
    let targets = "targets: [ arm64-macos ]";
    let stub = |install: &str, rest: &str| {
        format!("--- !tapi-tbd\ntbd-version: 4\n{targets}\ninstall-name: '{install}'\n{rest}")
    };
    let public = "/usr/lib/libInlinedValue.dylib";
    let list = format!("reexported-libraries:\n  - {targets}\n    libraries: [ '{public}' ]\n");
    let exports = format!("exports:\n  - {targets}\n    symbols: [ _value ]\n");
    let text = stub("/test/umbrella.dylib", &list) + &stub(public, &exports) + "...\n";
    std::fs::write(t.path().join("umbrella.tbd"), text).unwrap();
}

/// A new import comes from the first library that exports it. The state
/// recorded a provider for each name a dylib exports, used or not, but links
/// read only the names they need of a stub: a patch bound the name to a
/// dylib after the stub that comes first.
#[test]
fn new_imports_prefer_an_earlier_stub_to_a_later_dylib() {
    let Some(t) = have_arm64_clang().then(Project::new) else { return };
    t.compile("second", "arm64", ".text\n.globl _value,_keep\n_value: ret\n_keep: ret\n");
    t.dylib("second.o", "libsecond.dylib", "/test/second.dylib");
    umbrella(&t);
    for call in ["nop", "bl _value"] {
        t.compile("anchor", "arm64", &format!(".text\n.globl _anchor\n_anchor: bl _keep\n{call}\nret\n"));
        t.agrees(&["anchor.o", "umbrella.tbd", "libsecond.dylib"], true);
    }
}

/// A dylib dropped as unused (`-dead_strip_dylibs`) is still searched in
/// command-line order by a fresh link. A patch knew only the loaded ones:
/// it bound a new import to a later library that exports the name too.
#[test]
fn new_imports_prefer_an_earlier_dylib_the_link_left_out() {
    let Some(t) = have_arm64_clang().then(Project::new) else { return };
    t.compile("first", "arm64", ".text\n.globl _value\n_value: ret\n");
    t.compile("second", "arm64", ".text\n.globl _value,_keep\n_value: ret\n_keep: ret\n");
    for name in ["first", "second"] {
        t.dylib(&format!("{name}.o"), &format!("lib{name}.dylib"), &format!("/test/{name}.dylib"));
    }
    for call in ["nop", "bl _value"] {
        t.compile("anchor", "arm64", &format!(".text\n.globl _anchor\n_anchor: bl _keep\n{call}\nret\n"));
        t.agrees(&["anchor.o", "-dead_strip_dylibs", "libfirst.dylib", "libsecond.dylib"], true);
    }
    // One whose stub holds a public library it re-exports, with no file of
    // its own: nothing can read it by its name, and only a full link loads it.
    umbrella(&t);
    for call in ["nop", "bl _value"] {
        t.compile("anchor", "arm64", &format!(".text\n.globl _anchor\n_anchor: bl _keep\n{call}\nret\n"));
        t.agrees(&["anchor.o", "-dead_strip_dylibs", "umbrella.tbd", "libsecond.dylib"], true);
    }
}

/// A strong definition overriding a weak one of a dylib dropped as unused
/// marks the image MH_WEAK_DEFINES, without which dyld does not coalesce the
/// two. A patch asked only the loaded dylibs.
#[test]
fn definitions_can_override_a_weak_export_of_a_dylib_the_link_left_out() {
    let Some(t) = have_arm64_clang().then(Project::new) else { return };
    t.compile("weak", "arm64", ".text\n.globl _value\n.weak_definition _value\n_value: ret\n");
    t.dylib("weak.o", "libweak.dylib", "/test/weak.dylib");
    let args = ["anchor.o", "-dead_strip_dylibs", "libweak.dylib"];
    for extra in [
        "",
        ".globl _value\n_value: ret\n",
        ".globl _value\n_value: ret\n.globl _more\n_more: ret\n",
        "",
        ".comm _value,8,3\n",
    ] {
        t.compile("anchor", "arm64", &format!(".text\n.globl _anchor\n_anchor: ret\n{extra}"));
        let log = success(t.link(&args, true, false)).stderr;
        success(t.link(&args, true, true));
        let weak_defines = |name: &str| std::fs::read(t.path().join(name)).unwrap()[25] & 0x80 != 0;
        assert_eq!(weak_defines("fresh/out"), !extra.is_empty());
        assert_eq!(weak_defines("out"), !extra.is_empty(), "{extra}: {}", String::from_utf8_lossy(&log));
    }
}

/// A member whose last demanded definition moved elsewhere is no longer
/// loaded, though it also declares a common some loose object declares: the
/// proof that members stay loaded took the common for the member's own.
#[test]
fn a_common_a_loose_object_declares_does_not_keep_a_member() {
    let Some(t) = have_arm64_clang().then(Project::new) else { return };
    let value = ".globl _value\n_value: ret\n";
    t.compile("loose", "arm64", ".text\n.globl _loose\n_loose: ret\n.comm _shared,8,3\n");
    let load = "adrp x8, _shared@GOTPAGE\nldr x8, [x8, _shared@GOTPAGEOFF]";
    t.compile("anchor", "arm64", &format!(".text\n.globl _anchor\n_anchor: bl _value\n{load}\nret\n"));
    for (mover, member) in [("", value), (value, "")] {
        t.compile("mover", "arm64", &format!(".text\n.globl _mover\n_mover: ret\n{mover}.subsections_via_symbols\n"));
        let member = format!(".text\n.globl _member\n_member: ret\n{member}.comm _shared,8,3\n");
        t.compile("unused", "arm64", &format!("{member}.subsections_via_symbols\n"));
        t.archive();
        t.agrees(&["anchor.o", "mover.o", "loose.o", "libunused.a"], true);
    }
}

/// `-dead_strip` drops an absolute symbol nothing refers to any more; it has
/// no atom, and a patch kept it.
#[test]
fn dead_absolute_symbols_leave_the_image() {
    let Some(t) = have_arm64_clang().then(Project::new) else { return };
    t.compile("holder", "arm64", ".text\n.globl _used\n_used: ret\n.globl _constant\n_constant = 42\n");
    for word in ["_constant", "0"] {
        let data = format!(".data\n.p2align 3\n_word: .quad {word}\n");
        let code = ".text\n.globl _anchor\n_anchor: bl _used\nadrp x8, _word@PAGE\nldr x8, [x8, _word@PAGEOFF]\nret\n";
        t.compile("anchor", "arm64", &format!("{code}{data}.subsections_via_symbols\n"));
        t.agrees(&["anchor.o", "holder.o", "-dead_strip", "-exported_symbol", "_anchor"], true);
    }
}

/// A common is searched for in archives once more, for a member that defines
/// it as data. A member the link left out can come to do so without its
/// names changing: a patch kept the common, and the program read zero.
#[test]
fn unused_members_can_start_overriding_a_common() {
    skip_unless!(have_arm64_clang());
    for incremental in [false, true] {
        let t = Project::new();
        t.compile("anchor", "arm64", ".text\n.globl _anchor\n_anchor: ret\n.comm _shared,8,3\n");
        for shared in [
            ".comm _shared,8,3\n",
            ".data\n.globl _shared\n_shared: .quad 42\n",
            ".globl _shared\n_shared: ret\n",
            ".data\n.globl _shared\n_shared: .quad 42\n",
        ] {
            t.compile("unused", "arm64", &format!(".text\n.globl _unused\n_unused: ret\n{shared}"));
            t.archive();
            t.agrees(&["anchor.o", "libunused.a"], incremental);
        }
    }
}

/// A member loaded for one name defines a second that a library, or a loose
/// object's common, supplied first. When the first is no longer used the
/// second alone does not load the member: a patch took it for a demand.
#[test]
fn a_name_something_earlier_supplies_does_not_keep_a_member() {
    let Some(t) = have_arm64_clang().then(Project::new) else { return };
    t.compile("library", "arm64", ".text\n.globl _shared\n_shared: ret\n");
    t.dylib("library.o", "liblibrary.dylib", "/test/library.dylib");
    t.compile("common", "arm64", ".comm _shared,8,3\n");
    t.compile("unused", "arm64", ".text\n.globl _only\n_only: ret\n.globl _shared\n_shared: ret\n");
    t.archive();
    for earlier in [&["liblibrary.dylib"][..], &["liblibrary.dylib", "-dead_strip_dylibs"], &["common.o"]] {
        for word in ["_only", "0"] {
            let data = format!(".data\n.p2align 3\n.globl _anchor\n_anchor: .quad _shared\n.quad {word}\n");
            t.compile("anchor", "arm64", &data);
            t.agrees(&[&["anchor.o"][..], earlier, &["libunused.a"]].concat(), true);
        }
    }
}

/// `-undefined dynamic_lookup` lets dead code refer to a name that nothing
/// defines. A full link loads a member that comes to define it: a patch had
/// no record of the reference. A patch in between keeps the record.
#[test]
fn a_member_that_defines_a_name_only_dead_code_uses_is_loaded() {
    const ARGS: [&str; 5] = ["user.o", "libunused.a", "-dead_strip", "-undefined", "dynamic_lookup"];
    let Some(t) = have_arm64_clang().then(Project::new) else { return };
    let user = |body: &str| format!(".text\n.globl _user\n_user: ret\n_dead: {body}\nret\n.subsections_via_symbols\n");
    for before in [&["bl _late"][..], &["bl _late", "nop\nbl _late"]] {
        t.compile("unused", "arm64", ".text\n.globl _other\n_other: ret\n");
        t.archive();
        let mut log = Vec::new();
        for body in before {
            t.compile("user", "arm64", &user(body));
            log = success(t.link(&ARGS, true, false)).stderr;
        }
        assert_eq!(String::from_utf8_lossy(&log).contains("patch-link:"), before.len() > 1);
        t.compile("unused", "arm64", ".text\n.globl _other\n_other: ret\n.globl _late\n_late: ret\n");
        t.archive();
        let log = success(t.link(&ARGS, true, false)).stderr;
        let image = std::fs::read(t.path().join("out")).unwrap();
        let symbols = bald_test_support_macho::image::symbol_table(&image);
        assert!(symbols.iter().any(|symbol| symbol.name == "_late"), "{before:?}: {}", String::from_utf8_lossy(&log));
    }
}

/// `-dead_strip` leaves out an absolute symbol nothing uses. An edit that
/// uses it was patched to import the name from a library instead, and one
/// that defines the name again linked where a full link reports a duplicate.
#[test]
fn edits_see_the_absolute_symbols_and_commons_the_link_left_out() {
    let Some(t) = have_arm64_clang().then(Project::new) else { return };
    t.compile("library", "arm64", ".text\n.globl _value\n_value: ret\n");
    t.dylib("library.o", "liblibrary.dylib", "/test/library.dylib");
    let args = ["anchor.o", "holder.o", "liblibrary.dylib", "-dead_strip", "-exported_symbol", "_anchor"];
    for (definition, address) in [(".globl _value\n_value = 42\n", Some(42)), (".comm _value,8,3\n", None)] {
        t.compile("holder", "arm64", &format!("{definition}.subsections_via_symbols\n"));
        for word in ["0", "_value"] {
            let data = format!(".data\n.p2align 3\n.globl _anchor\n_anchor: .quad {word}\n.quad 1\n");
            t.compile("anchor", "arm64", &format!("{data}.subsections_via_symbols\n"));
            let log = success(t.link(&args, true, false)).stderr;
            let image = std::fs::read(t.path().join("out")).unwrap();
            let symbols = bald_test_support_macho::image::symbol_table(&image);
            let value = symbols.iter().find(|symbol| symbol.name == "_value");
            let log = String::from_utf8_lossy(&log);
            assert_eq!(value.is_some_and(|value| value.n_type & 0xe != 0), word == "_value", "{definition}: {log}");
            assert!(value.is_none() || address.is_none_or(|address| value.unwrap().n_value == address), "{log}");
        }
    }
    t.compile("holder", "arm64", ".globl _value\n_value = 42\n.subsections_via_symbols\n");
    for (extra, links) in [("", true), (".globl _value\n_value: .quad 2\n", false)] {
        let data = format!(".data\n.p2align 3\n.globl _anchor\n_anchor: .quad 1\n{extra}");
        t.compile("anchor", "arm64", &format!("{data}.subsections_via_symbols\n"));
        assert_eq!(t.link(&args, true, false).status.success(), links, "{extra}");
    }
}

/// A new reference to a member the image already links can load it before
/// the one whose weak copy won, and its own then wins.
#[test]
fn a_new_reference_can_change_which_weak_copy_is_read_first() {
    let Some(t) = have_arm64_clang().then(Project::new) else { return };
    let weak = |value: u32| format!(".globl _w\n.private_extern _w\n.weak_definition _w\n_w: .quad {value}\n");
    t.compile("unused", "arm64", &format!(".data\n.p2align 3\n.globl _member\n_member: .quad 1\n{}", weak(1)));
    t.archive();
    let user = |data: &str| format!(".data\n.p2align 3\n.globl _user\n_user: .quad _member\n{data}");
    t.compile("user", "arm64", &user(&weak(2)));
    for word in ["0", "_member"] {
        t.compile("anchor", "arm64", &format!(".data\n.p2align 3\n.globl _anchor\n_anchor: .quad {word}\n"));
        t.agrees(&["anchor.o", "libunused.a", "user.o"], true);
    }
}

/// An object that starts to define a name takes it from the archive member
/// that supplied it, which then does not load, also where the same edit
/// changes the member.
#[test]
fn a_name_defined_outside_an_edited_member_unloads_it() {
    let Some(t) = have_arm64_clang().then(Project::new) else { return };
    let copy = |hidden: &str| format!(".globl _w\n{hidden}.weak_definition _w\n.p2align 3\n_w: .quad 6\n");
    let anchor = ".data\n.p2align 3\n.globl _anchor\n_anchor: .quad _w\n";
    for (held, added) in
        [(copy(".private_extern _w\n"), ".globl _w\n.p2align 3\n_w: .quad 7\n".to_owned()), (copy(""), copy(""))]
    {
        for (value, extra) in [(1, ""), (2, &*added)] {
            t.compile("unused", "arm64", &format!(".data\n.globl _member\n.p2align 3\n_member: .quad {value}\n{held}"));
            t.archive();
            t.compile("anchor", "arm64", &format!("{anchor}{extra}.subsections_via_symbols\n"));
            t.agrees(&["anchor.o", "libunused.a"], true);
        }
    }
}
