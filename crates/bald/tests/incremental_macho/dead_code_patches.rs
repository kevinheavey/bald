//! Patches of objects that hold code a `-dead_strip` link drops, and of
//! objects whose literals other objects' were folded into.
use bald_test_support_incremental::PATCHES_MACHO;
use bald_test_support_macho::image::{Symbol, symbol_table};
use bald_test_support_macho::macho::{Md, have_tools};

fn link(t: &Md, inputs: &[&std::path::Path], extra: &[&str], cold: bool) -> String {
    let mut command = bald_test_support_macho::macho::link_command();
    command
        .args(bald_test_support_incremental::SERIAL_INCREMENTAL)
        .args(bald_test_support_incremental::dylib_args("arm64", "11", "/dead"))
        .args(extra)
        .args(inputs);
    crate::link_edit(t, &mut command, cold)
}

fn symbols(t: &Md, path: &str) -> Vec<Symbol> {
    symbol_table(&bald_test_support_incremental::read_output(t.path(path)).unwrap())
}

/// The names an image's symbol table holds, stabs aside, sorted.
fn names(t: &Md, path: &str) -> Vec<String> {
    let mut names: Vec<String> =
        (symbols(t, path).into_iter()).filter(|symbol| symbol.n_type & 0xe0 == 0).map(|symbol| symbol.name).collect();
    names.sort();
    names
}

/// A changed object's dead code refers to a definition dead stripping
/// dropped, in an object of 17 MB: the patch placed that object too (a
/// Rust edit pulled hundreds this way) and declined it as too large. A
/// full link keeps nothing of it, nor does the patch now.
#[test]
fn dead_code_pulls_nothing_into_a_patch() {
    bald_test_support_host_tools::skip_unless!(have_tools());
    let t = Md::new();
    std::fs::create_dir(t.path("fresh")).unwrap();
    let assemble =
        |name: &str, source: &str| t.compile(&["clang", "-target", "arm64-apple-macos11"], name, source, &[]);
    let large = assemble(
        "c.s",
        ".text\n.private_extern _helper\n.p2align 2\n_helper: adrp x0, _pad@PAGE\nret\n\
         .data\n.private_extern _pad\n_pad: .space 17000000\n.subsections_via_symbols\n",
    );
    let changed = |body: &str| {
        assemble(
            "a.s",
            &format!(
                ".text\n.private_extern _unused\n.p2align 2\n_unused: b _helper\n\
                 .globl _ea\n.p2align 2\n_ea: {body}\nret\n.subsections_via_symbols\n"
            ),
        )
    };
    let flags = ["-dead_strip"];
    link(&t, &[&changed("mov x0, #1"), &large], &flags, false);
    // A size change: the general placer, not a byte patch.
    let edited = changed("mov x0, #2\nadd x0, x0, #1");
    let log = link(&t, &[&edited, &large], &flags, false);
    assert_eq!(log.contains("patch-link:"), PATCHES_MACHO, "{log}");
    assert!(!log.contains("patch-plain:"), "{log}");
    link(&t, &[&edited, &large], &flags, true);
    assert_eq!(names(&t, "out"), names(&t, "fresh/out"));
    assert!(!names(&t, "out").iter().any(|name| name == "_helper"));
}

/// An unchanged object's name for a C string the linker folded into a
/// changed object's identical one lies inside that object's old atom, so
/// a patch took it for the changed object's and dropped it; a full link
/// keeps it (typst's `.llvm.` anonymous constants, folded across crates).
#[test]
fn patches_keep_names_folded_into_a_changed_literal() {
    bald_test_support_host_tools::skip_unless!(have_tools());
    let t = Md::new();
    std::fs::create_dir(t.path("fresh")).unwrap();
    let assemble =
        |name: &str, source: &str| t.compile(&["clang", "-target", "arm64-apple-macos11"], name, source, &[]);
    let literal = |name: &str| {
        format!(".section __TEXT,__cstring,cstring_literals\n.private_extern {name}\n{name}: .asciz \"shared text\"\n")
    };
    let changed = |body: &str| {
        assemble(
            "a.s",
            &format!(
                ".text\n.globl _ea\n.p2align 2\n_ea: adrp x0, _sa@PAGE\n{body}\nret\n{}.subsections_via_symbols\n",
                literal("_sa")
            ),
        )
    };
    let unchanged = assemble(
        "b.s",
        &format!(
            ".text\n.globl _eb\n.p2align 2\n_eb: adrp x0, _sb@PAGE\nret\n{}.subsections_via_symbols\n",
            literal("_sb")
        ),
    );
    link(&t, &[&changed("nop"), &unchanged], &[], false);
    let edited = changed("nop\nnop");
    let log = link(&t, &[&edited, &unchanged], &[], false);
    assert_eq!(log.contains("patch-link:"), PATCHES_MACHO, "{log}");
    assert!(!log.contains("patch-plain:"), "{log}");
    link(&t, &[&edited, &unchanged], &[], true);
    assert_eq!(names(&t, "out"), names(&t, "fresh/out"));
    assert!(names(&t, "out").iter().any(|name| name == "_sb"), "the folded `_sb` is gone");
}

/// An unchanged object's dead code refers to a function too. A patch that
/// copied the object's record forgot that only dead code did, so a later
/// edit dropping the last live reference kept the function.
#[test]
fn dead_references_stay_dead_over_a_patch() {
    bald_test_support_host_tools::skip_unless!(have_tools());
    let t = Md::new();
    std::fs::create_dir(t.path("fresh")).unwrap();
    let assemble =
        |name: &str, source: &str| t.compile(&["clang", "-target", "arm64-apple-macos11"], name, source, &[]);
    let holder = assemble(
        "b.s",
        ".text\n.globl _helper\n.p2align 2\n_helper: ret\n\
         .globl _other\n.p2align 2\n_other: ret\n.subsections_via_symbols\n",
    );
    let user = assemble(
        "c.s",
        ".text\n.globl _unused\n.p2align 2\n_unused: b _helper\n\
         .globl _used\n.p2align 2\n_used: ret\n.subsections_via_symbols\n",
    );
    let flags = ["-dead_strip", "-exported_symbol", "_ea"];
    for body in ["bl _helper", "nop\nbl _helper\nnop", "nop"] {
        let source =
            format!(".text\n.globl _ea\n.p2align 2\n_ea: {body}\nbl _other\nbl _used\nret\n.subsections_via_symbols\n");
        let changed = assemble("a.s", &source);
        let log = link(&t, &[&changed, &holder, &user], &flags, false);
        if body.starts_with("nop\n") {
            assert_eq!(log.contains("patch-link:"), PATCHES_MACHO, "{log}");
        }
        link(&t, &[&changed, &holder, &user], &flags, true);
        assert_eq!(names(&t, "out"), names(&t, "fresh/out"), "{body}");
    }
}

/// A dylib exports no hidden definition, so one that nothing calls any more
/// dies, with the import only it used: a patch took each for a root.
#[test]
fn hidden_functions_a_dylib_stops_calling_release_their_imports() {
    bald_test_support_host_tools::skip_unless!(have_tools());
    let flags = ["-dead_strip", "-undefined", "dynamic_lookup"];
    for hidden in [".private_extern _g", ".globl _g\n.weak_def_can_be_hidden _g"] {
        let t = Md::new();
        std::fs::create_dir(t.path("fresh")).unwrap();
        let assemble = |name: &str, source: &str| {
            t.cc_for("arm64-apple-macos11", name, &format!(".text\n{source}\n.subsections_via_symbols\n"))
        };
        let caller = |body: &str| assemble("a.s", &format!(".globl _ea\n.p2align 2\n_ea: {body}\nbl _keep\nret"));
        let callee = format!("{hidden}\n.p2align 2\n_g: bl _printf\nret\n.globl _keep\n.p2align 2\n_keep: ret");
        let callee = assemble("b.s", &callee);
        for body in ["bl _g", "nop\nbl _g", "nop"] {
            let object = caller(body);
            link(&t, &[&object, &callee], &flags, false);
            link(&t, &[&object, &callee], &flags, true);
            assert_eq!(names(&t, "out"), names(&t, "fresh/out"), "{hidden}: {body}");
        }
    }
}

/// An export list that names a hidden function does not export it, and so
/// does not keep it: a patch took a name listed without wildcards for a
/// root.
#[test]
fn a_listed_hidden_function_nothing_calls_dies() {
    bald_test_support_host_tools::skip_unless!(have_tools());
    for listed in ["_f", "_*"] {
        let flags =
            ["-dead_strip", "-exported_symbol", "_ea", "-exported_symbol", listed, "-undefined", "dynamic_lookup"];
        let t = Md::new();
        std::fs::create_dir(t.path("fresh")).unwrap();
        let assemble = |name: &str, source: &str| {
            t.cc_for("arm64-apple-macos11", name, &format!(".text\n{source}\n.subsections_via_symbols\n"))
        };
        let hidden = assemble("a.s", ".private_extern _f\n.p2align 2\n_f: bl _puts\nret");
        for body in ["bl _f", "nop\nbl _f", "nop"] {
            let object = assemble("b.s", &format!(".globl _ea\n.p2align 2\n_ea: {body}\nret"));
            link(&t, &[&hidden, &object], &flags, false);
            link(&t, &[&hidden, &object], &flags, true);
            assert_eq!(names(&t, "out"), names(&t, "fresh/out"), "{listed}: {body}");
        }
    }
}

/// An object's weak copy of a function lost to a strong definition, and
/// was all that used it. An edit that dropped the copy left the function
/// in the image, and what only it imported bound.
#[test]
fn a_dropped_weak_copy_releases_the_definition_it_used() {
    bald_test_support_host_tools::skip_unless!(have_tools());
    let flags = ["-dead_strip", "-exported_symbol", "_ea", "-undefined", "dynamic_lookup"];
    let t = Md::new();
    std::fs::create_dir(t.path("fresh")).unwrap();
    let assemble = |name: &str, source: &str| {
        t.cc_for("arm64-apple-macos11", name, &format!(".text\n{source}\n.subsections_via_symbols\n"))
    };
    let strong = assemble("a.s", ".globl _f\n.p2align 2\n_f: bl _puts\nret");
    let copy = ".globl _f\n.weak_definition _f\n.p2align 2\n_f: ret";
    for (body, copy) in [("bl _f", copy), ("nop\nbl _f", copy), ("nop", "")] {
        let object = assemble("b.s", &format!(".globl _ea\n.p2align 2\n_ea: {body}\nret\n{copy}"));
        link(&t, &[&strong, &object], &flags, false);
        link(&t, &[&strong, &object], &flags, true);
        assert_eq!(names(&t, "out"), names(&t, "fresh/out"), "{body}");
    }
}

/// A weak copy that lost is not in the image, with or without
/// `-dead_strip`, and uses no import: one it alone still names goes with
/// its last user, and none comes in for it.
#[test]
fn a_losing_weak_copy_uses_no_import() {
    bald_test_support_host_tools::skip_unless!(have_tools());
    for flags in [&["-undefined", "dynamic_lookup"][..], &["-undefined", "dynamic_lookup", "-dead_strip"]] {
        for winner in ["", "\n.weak_definition _f"] {
            let t = Md::new();
            std::fs::create_dir(t.path("fresh")).unwrap();
            let assemble = |name: &str, source: &str| {
                t.cc_for("arm64-apple-macos11", name, &format!(".text\n{source}\n.subsections_via_symbols\n"))
            };
            let first = |body: &str| assemble("a.s", &format!(".globl _f{winner}\n.p2align 2\n_f: {body}\nret"));
            let second = |body: &str| {
                let source = format!(
                    ".globl _ea\n.p2align 2\n_ea: bl _f\nret\n\
                     .globl _f\n.weak_definition _f\n.p2align 2\n_f: {body}\nret"
                );
                assemble("b.s", &source)
            };
            for (step, bodies) in [
                ("bl _puts", "bl _puts"),
                ("nop", "bl _puts"),
                ("nop", "nop"),
                ("nop", "bl _puts"),
                ("bl _puts", "nop"),
            ]
            .into_iter()
            .enumerate()
            {
                let inputs = [&*first(bodies.0), &second(bodies.1)];
                link(&t, &inputs, flags, false);
                link(&t, &inputs, flags, true);
                assert_eq!(names(&t, "out"), names(&t, "fresh/out"), "{flags:?} {winner} {step}");
            }
        }
    }
}

/// The first of two weak copies wins, and is exported, though hidden in
/// its own object, because the other is visible. An edit that drops the
/// last use left it exported, and bound by its name.
#[test]
fn a_hidden_winner_with_a_visible_copy_dies_with_its_last_use() {
    bald_test_support_host_tools::skip_unless!(have_tools());
    let flags = ["-dead_strip", "-e", "_ea", "-undefined", "dynamic_lookup"];
    let t = Md::new();
    let assemble = |name: &str, source: &str| {
        t.cc_for("arm64-apple-macos11", name, &format!(".text\n{source}\n.subsections_via_symbols\n"))
    };
    let copy = ".globl _f\n.weak_definition _f\n.p2align 2\n_f: ret";
    let winner = assemble("a.s", &format!(".private_extern _f\n{copy}"));
    let visible = assemble("b.s", copy);
    let system = t.path("libSystem.tbd");
    let stub = "--- !tapi-tbd\ntbd-version: 4\ntargets: [ arm64-macos ]\ninstall-name: '/usr/lib/libSystem.B.dylib'\n\
                exports:\n  - targets: [ arm64-macos ]\n    symbols: [ dyld_stub_binder ]\n...\n";
    std::fs::write(&system, stub).unwrap();
    std::fs::create_dir(t.path("fresh")).unwrap();
    for body in ["bl _f", "nop\nbl _f", "nop"] {
        let user = assemble("c.s", &format!(".globl _ea\n.p2align 2\n_ea: {body}\nret"));
        for cold in [false, true] {
            let mut command = bald_test_support_macho::macho::link_command();
            command
                .args(bald_test_support_incremental::SERIAL_INCREMENTAL)
                .args(["-arch", "arm64", "-platform_version", "macos", "11", "11"])
                .args(flags)
                .args([&winner, &visible, &user, &system]);
            crate::link_edit(&t, &mut command, cold);
        }
        assert_eq!(names(&t, "out"), names(&t, "fresh/out"), "{body}");
    }
}

/// Dead stripping dropped a strong function nothing used. A weak copy that
/// an edit brings, and calls, still loses to it: a patch called the copy.
#[test]
fn a_new_weak_copy_loses_to_a_stripped_strong_definition() {
    bald_test_support_host_tools::skip_unless!(have_tools());
    let flags = ["-dead_strip", "-exported_symbol", "_ea", "-undefined", "dynamic_lookup"];
    for hidden in ["", ".private_extern _f\n"] {
        let t = Md::new();
        std::fs::create_dir(t.path("fresh")).unwrap();
        let assemble = |name: &str, source: &str| {
            t.cc_for("arm64-apple-macos11", name, &format!(".text\n{source}\n.subsections_via_symbols\n"))
        };
        let strong = assemble("b.s", ".globl _f\n.p2align 2\n_f: mov w0, #1\nret");
        let copy = format!("{hidden}.globl _f\n.weak_definition _f\n.p2align 2\n_f: mov w0, #2\nret");
        for (body, copy) in [("nop", ""), ("nop\nnop", ""), ("bl _f", &*copy), ("nop", ""), ("bl _f", "")] {
            let object = assemble("a.s", &format!(".globl _ea\n.p2align 2\n_ea: {body}\nret\n{copy}"));
            for cold in [false, true] {
                link(&t, &[&object, &strong], &flags, cold);
                let path = t.path(if cold { "fresh/out" } else { "out" });
                let image = bald_test_support_incremental::read_output(path).unwrap();
                if let Some(f) = symbol_table(&image).iter().find(|symbol| symbol.name == "_f") {
                    let code = bald_test_support_macho::image::read_at_vmaddr(&image, f.n_value, 4).unwrap();
                    // `mov w0, #1`
                    assert_eq!(code, 0x5280_0020u32.to_le_bytes(), "{hidden}{body} cold={cold}");
                }
            }
            assert_eq!(names(&t, "out"), names(&t, "fresh/out"), "{hidden}{body}");
        }
    }
}

/// The edit that drops the last use of a hidden function also has it call
/// a library's. A patch kept the function, and bound the new import.
#[test]
fn a_function_that_dies_brings_in_no_import() {
    bald_test_support_host_tools::skip_unless!(have_tools());
    let flags = ["-dead_strip", "-exported_symbol", "_e*"];
    let t = Md::new();
    let system = t.path("libSystem.tbd");
    let stub = "--- !tapi-tbd\ntbd-version: 4\ntargets: [ arm64-macos ]\ninstall-name: '/usr/lib/libSystem.B.dylib'\n\
                exports:\n  - targets: [ arm64-macos ]\n    symbols: [ dyld_stub_binder, _puts ]\n...\n";
    std::fs::write(&system, stub).unwrap();
    std::fs::create_dir(t.path("fresh")).unwrap();
    let assemble = |name: &str, source: &str| {
        t.cc_for("arm64-apple-macos11", name, &format!(".text\n{source}\n.subsections_via_symbols\n"))
    };
    for (body, hidden) in [("bl _f", "nop"), ("nop\nbl _f", "nop"), ("nop", "bl _puts")] {
        let user = assemble("a.s", &format!(".globl _ea\n.p2align 2\n_ea: {body}\nret"));
        let owner = format!(".globl _eb\n.p2align 2\n_eb: ret\n.private_extern _f\n.p2align 2\n_f: {hidden}\nret");
        let owner = assemble("b.s", &owner);
        for cold in [false, true] {
            link(&t, &[&user, &owner, &system], &flags, cold);
        }
        // Code nothing reaches may stay behind, but no import for it.
        let imported = |path: &str| names(&t, path).contains(&"_puts".to_owned());
        assert_eq!(imported("out"), imported("fresh/out"), "{body}");
    }
}
