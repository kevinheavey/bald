//! Objective-C in patches: selector stubs (`_objc_msgSend$name`), the merged
//! image info and class names.
use bald_test_support_base::bald_executable;
use bald_test_support_host_tools::skip_unless;
use bald_test_support_incremental::PATCHES_MACHO;
use bald_test_support_macho::macho::{have_tools, nm_has, objdump};
use std::process::Command;

/// A patch that adds a selector puts its reference in front of the others
/// and its stub after the last function. The other references keep what they
/// hold, and the stub keeps its symbol when its caller, which may end where
/// the stub starts, is edited again.
#[test]
fn a_selector_a_patch_adds_leaves_the_others_and_keeps_its_symbol() {
    skip_unless!(have_tools());
    for arm in [true, false] {
        let (arch, call, nop) = if arm { ("arm64", "bl", "mov w0, #1") } else { ("x86_64", "callq", "movl $1, %eax") };
        for length in 0..12 {
            let tmp = bald_test_support_incremental::fixture();
            let dir = tmp.path();
            let compile = |name: &str, body: &str| {
                let triple = format!("{arch}-apple-macos14");
                bald_test_support_incremental::compile_asm(dir, &triple, name, body);
            };
            std::fs::write(
                dir.join("objc.tbd"),
                format!(
                    "--- !tapi-tbd\ntbd-version: 4\ntargets: [ {arch}-macos ]\n\
                     install-name: '/usr/lib/libobjc.A.dylib'\nexports:\n  - targets: [ {arch}-macos ]\n    \
                     symbols: [ _objc_msgSend, __tlv_bootstrap ]\n...\n"
                ),
            )
            .unwrap();
            compile("first", &format!(".text\n.globl _first\n_first: {call} \"_objc_msgSend$first\"\nret\n"));
            // Thread-local data, which the edited object writes too, follows
            // the selector references.
            let edit = |calls: bool, value: u32| {
                let mut body = format!("{nop}\n").repeat(length);
                if calls {
                    body.push_str(&format!("{call} \"_objc_msgSend$second\"\n"));
                }
                format!(
                    ".text\n.globl _edit\n.p2align 4\n_edit: {body}ret\n\
                     .section __DATA,__thread_data,thread_local_regular\n_v$tlv$init: .quad {value}\n\
                     .section __DATA,__thread_vars,thread_local_variables\n.globl _v\n\
                     _v: .quad __tlv_bootstrap\n.quad 0\n.quad _v$tlv$init\n.subsections_via_symbols\n"
                )
            };
            let link = || {
                let mut command = Command::new(bald_executable());
                command
                    .current_dir(dir)
                    .args(bald_test_support_incremental::SERIAL_INCREMENTAL)
                    .args(bald_test_support_incremental::dylib_args(arch, "14", "/selectors.dylib"))
                    // For objdump to read the references.
                    .arg("-no_fixup_chains")
                    .args(["first.o", "edit.o", "objc.tbd", "-o", "out"])
                    .env("BALD_CACHE", bald_test_support_incremental::cache(dir, false));
                bald_test_support_incremental::checked(&mut command)
            };
            compile("edit", &edit(false, 1));
            link();
            for value in [2, 3] {
                compile("edit", &edit(true, value));
                let log = link();
                assert_eq!(log.contains("patch-link:"), PATCHES_MACHO, "{arch}, {length}: {log}");
                let out = dir.join("out");
                let references = objdump(&["--macho", "--section=__DATA,__objc_selrefs"], &out);
                for name in ["first", "second"] {
                    assert!(
                        references.lines().any(|line| line.ends_with(&format!(":{name}"))),
                        "{arch}, {length}, {value}: {references}"
                    );
                    let stub = format!("_objc_msgSend${name}");
                    assert!(nm_has(&out, &stub), "{arch}, {length}, {value}: no {stub}");
                }
            }
        }
    }
}

/// New selectors' references go in front of the others, so the section starts
/// lower. The edited object's own reference went down with it, onto a new one.
#[test]
fn selectors_a_patch_adds_leave_the_edited_objects_own_reference() {
    skip_unless!(have_tools());
    for (arch, call) in [("arm64", "bl"), ("x86_64", "callq")] {
        let tmp = bald_test_support_incremental::fixture();
        let dir = tmp.path();
        let compile = |name: &str, body: &str| {
            let triple = format!("{arch}-apple-macos14");
            bald_test_support_incremental::compile_asm(dir, &triple, name, body);
        };
        let stub = format!(
            "--- !tapi-tbd\ntbd-version: 4\ntargets: [ {arch}-macos ]\ninstall-name: '/usr/lib/libobjc.A.dylib'\n\
             exports:\n  - targets: [ {arch}-macos ]\n    symbols: [ _objc_msgSend ]\n...\n"
        );
        std::fs::write(dir.join("objc.tbd"), stub).unwrap();
        let cell = |name: &str| {
            format!(
                ".section __TEXT,__objc_methname,cstring_literals\nl_{name}: .asciz \"{name}\"\n\
                 .section __DATA,__objc_selrefs,literal_pointers,no_dead_strip\n.p2align 3\n.quad l_{name}\n"
            )
        };
        compile(
            "first",
            &format!(".text\n.globl _first\n_first: {call} \"_objc_msgSend$first\"\nret\n{}", cell("other")),
        );
        let mut names = vec!["first", "other", "own"];
        for added in [&[][..], &["second"], &["third", "fourth"]] {
            names.extend(added);
            let calls: String = (names[3..].iter()).map(|name| format!("{call} \"_objc_msgSend${name}\"\n")).collect();
            compile("edit", &format!(".text\n.globl _edit\n.p2align 4\n_edit: {calls}ret\n{}", cell("own")));
            let mut command = Command::new(bald_executable());
            command
                .current_dir(dir)
                .args(bald_test_support_incremental::SERIAL_INCREMENTAL)
                .args(bald_test_support_incremental::dylib_args(arch, "14", "/selectors.dylib"))
                // For objdump to read the references.
                .arg("-no_fixup_chains")
                .args(["first.o", "edit.o", "objc.tbd", "-o", "out"])
                .env("BALD_CACHE", bald_test_support_incremental::cache(dir, false));
            let log = bald_test_support_incremental::checked(&mut command);
            let patches = PATCHES_MACHO && !added.is_empty();
            assert_eq!(log.contains("patch-link:"), patches, "{arch}, {added:?}: {log}");
            let references = objdump(&["--macho", "--section=__DATA,__objc_selrefs"], &dir.join("out"));
            let mut found: Vec<&str> = (references.lines())
                .filter(|line| line.contains("__TEXT:"))
                .filter_map(|line| line.rsplit(':').next())
                .collect();
            let mut wanted = names.clone();
            found.sort_unstable();
            wanted.sort_unstable();
            assert_eq!(found, wanted, "{arch}, {added:?}: {references}");
            // dyld slides every one of them.
            let rebases = objdump(&["--macho", "--rebase"], &dir.join("out"));
            let slid = rebases.lines().filter(|line| line.contains("__objc_selrefs")).count();
            assert_eq!(slid, wanted.len(), "{arch}, {added:?}: {rebases}");
        }
    }
}

/// An object's selector references are one atom, named after the first. One
/// that lost some took its old place and left the others behind it, without
/// their fixups, where the runtime registers every selector it finds.
#[test]
fn selector_references_an_edit_drops_do_not_stay() {
    skip_unless!(have_tools());
    for arch in ["arm64", "x86_64"] {
        let tmp = bald_test_support_incremental::fixture();
        let dir = tmp.path();
        let compile = |object: &str, names: &[&str]| {
            let mut source = format!(".text\n.globl _{object}\n_{object}: ret\n");
            for name in names {
                source.push_str(&format!(
                    ".section __TEXT,__objc_methname,cstring_literals\nl_{name}: .asciz \"{name}\"\n"
                ));
            }
            source.push_str(".section __DATA,__objc_selrefs,literal_pointers,no_dead_strip\n.p2align 3\n");
            for name in names {
                source.push_str(&format!("_{object}_{name}: .quad l_{name}\n"));
            }
            source.push_str(".subsections_via_symbols\n");
            bald_test_support_incremental::compile_asm(dir, &format!("{arch}-apple-macos14"), object, &source);
        };
        // It holds both names, so that the edit drops neither string.
        compile("other", &["kept", "dropped"]);
        for names in [&["kept", "dropped"][..], &["kept"]] {
            compile("edit", names);
            let mut command = Command::new(bald_executable());
            command
                .current_dir(dir)
                .args(bald_test_support_incremental::SERIAL_INCREMENTAL)
                .args(bald_test_support_incremental::dylib_args(arch, "14", "/selectors.dylib"))
                // For objdump to read the references.
                .arg("-no_fixup_chains")
                .args(["other.o", "edit.o", "-o", "out"])
                .env("BALD_CACHE", bald_test_support_incremental::cache(dir, false));
            bald_test_support_incremental::checked(&mut command);
            let references = objdump(&["--macho", "--section=__DATA,__objc_selrefs"], &dir.join("out"));
            let cells = references.lines().filter(|line| line.starts_with("0000")).count();
            assert_eq!(cells, 2 + names.len(), "{arch}: {references}");
        }
    }
}

/// The full link merges every image-info record into the first object's. A
/// patch of that object must not put its own record back, nor need a full link
/// where the records agree.
#[test]
fn a_patch_keeps_the_merged_image_info_and_finds_class_names() {
    skip_unless!(have_tools());
    // The older target leaves the record in __DATA.
    for (arch, os, call) in [("arm64", "14", "bl"), ("x86_64", "10.14", "callq")] {
        // First and second record, the object edited, and whether it patches.
        for (first, second, edited, patches) in [
            (0x40, 0x40, "first", true),
            (0x40, 0x40, "second", true),
            (0x40, 0, "first", false),
            (0x40, 0, "second", true),
            (0, 0x40, "first", true),
        ] {
            let tmp = bald_test_support_incremental::fixture();
            let dir = tmp.path();
            let compile = |name: &str, flags: u32, body: &str| {
                let source = format!(
                    ".text\n.globl _{name}\n.p2align 4\n_{name}: {body}\nret\n\
                     .section __TEXT,__objc_classname,cstring_literals\nl_name: .asciz \"Class_{name}\"\n\
                     .section __DATA,__objc_const\n.globl _ro_{name}\n.p2align 3\n_ro_{name}: .quad l_name\n\
                     .section __DATA,__objc_imageinfo,regular,no_dead_strip\n.long 0\n.long {flags}\n\
                     .subsections_via_symbols\n"
                );
                bald_test_support_incremental::compile_asm(dir, &format!("{arch}-apple-macos{os}"), name, &source);
            };
            compile("first", first, "");
            compile("second", second, "");
            compile("third", first & second, "");
            let link = || {
                let mut command = Command::new(bald_executable());
                command
                    .current_dir(dir)
                    .args(bald_test_support_incremental::SERIAL_INCREMENTAL)
                    .args(bald_test_support_incremental::dylib_args(arch, os, "/info.dylib"))
                    .arg("-no_fixup_chains")
                    .args(["first.o", "second.o", "third.o", "-o", "out"])
                    .env("BALD_CACHE", bald_test_support_incremental::cache(dir, false));
                bald_test_support_incremental::checked(&mut command)
            };
            let info = || {
                let dump = objdump(&["--macho", "--section=__DATA,__objc_imageinfo"], &dir.join("out"));
                let moved = objdump(&["--macho", "--section=__DATA_CONST,__objc_imageinfo"], &dir.join("out"));
                let row = dump.lines().chain(moved.lines()).find_map(|line| line.split_once('\t'));
                row.map(|(_, bytes)| bytes.trim().to_owned())
            };
            link();
            let before = info();
            assert!(before.is_some(), "{arch}");
            for calls in 1..3 {
                let flags = if edited == "first" { first } else { second };
                compile(edited, flags, &format!("{call} _third\n").repeat(calls));
                let log = link();
                let case = format!("{arch}, {first:#x}, {second:#x}, {edited}, {calls}");
                assert_eq!(log.contains("patch-link:"), patches && PATCHES_MACHO, "{case}: {log}");
                assert_eq!(info(), before, "{case}");
                let names = objdump(&["--macho", "--section=__TEXT,__cstring"], &dir.join("out"));
                assert!(names.contains(&format!("Class_{edited}")), "{case}: {names}");
            }
        }
    }
}
