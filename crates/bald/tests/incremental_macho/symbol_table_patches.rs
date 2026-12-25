#![cfg(unix)]
use bald_test_support_macho::image::{Symbol, symbol_table};
use bald_test_support_macho::macho::{Md, have_tools};

const N_GSYM: u8 = 0x20;

/// Links `inputs` into a dylib, patching (`cold` false) or fresh.
fn link(t: &Md, inputs: &[&std::path::Path], cold: bool) -> String {
    link_with(t, inputs, &[], cold)
}

fn link_with(t: &Md, inputs: &[&std::path::Path], options: &[&str], cold: bool) -> String {
    let mut command = bald_test_support_macho::macho::link_command();
    command
        .args(bald_test_support_incremental::SERIAL_INCREMENTAL)
        .args(bald_test_support_incremental::dylib_args("arm64", "11", "/symtab"))
        .args(options)
        .args(inputs);
    crate::link_edit(t, &mut command, cold)
}

fn refs(paths: &[std::path::PathBuf]) -> Vec<&std::path::Path> {
    paths.iter().map(std::path::PathBuf::as_path).collect()
}

fn symbols(t: &Md, path: &str) -> Vec<Symbol> {
    symbol_table(&bald_test_support_incremental::read_output(t.path(path)).unwrap())
}

/// A patch rebuilds a changed object's debug-map group, and with it the
/// `N_GSYM` of each tentative definition the object owns: none was written,
/// so dsymutil could not place the variable's debug information.
#[test]
fn patched_debug_maps_keep_owned_commons() {
    bald_test_support_host_tools::skip_unless!(have_tools());
    let t = Md::new();
    std::fs::create_dir(t.path("fresh")).unwrap();
    let compile = |source: &str| {
        t.compile(&["clang", "-target", "arm64-apple-macos11"], "a.c", source, &["-g", "-O1", "-fcommon"])
    };
    let object = compile("int gc;\nint fa(int x) { return x + gc; }\n");
    link(&t, &[&object], false);
    let object = compile("int gc;\nint fb(void) { return 2; }\nint fa(int x) { return x + gc + 1; }\n");
    let log = link(&t, &[&object], false);
    // A new symbol: the patch rebuilds the symbol table.
    assert!(log.contains("patch-link:") && !log.contains("patch-plain:"), "{log}");
    link(&t, &[&object], true);
    let commons = |path| -> Vec<(u8, u64)> {
        (symbols(&t, path).into_iter())
            .filter(|symbol| symbol.n_type == N_GSYM && symbol.name == "_gc")
            .map(|symbol| (symbol.n_sect, symbol.n_value))
            .collect()
    };
    let fresh = commons("fresh/out");
    assert!(matches!(fresh[..], [(section, _)] if section != 0), "{fresh:?}");
    assert_eq!(commons("out"), fresh);
}

/// A label just past a changed atom's last byte (`_end:`) went with the
/// atom only when inside it: a patch kept the old entry beside the new one,
/// a second definition of a global. A global there names its own object,
/// and an unchanged neighbour starting at that address keeps its labels.
#[test]
fn patches_replace_labels_at_the_end_of_changed_atoms() {
    bald_test_support_host_tools::skip_unless!(have_tools());
    for changed_last in [false, true] {
        let t = Md::new();
        std::fs::create_dir(t.path("fresh")).unwrap();
        let changed = |words: &str| {
            t.cc_for(
                "arm64-apple-macos11",
                "a.s",
                &format!(
                    ".text\n.globl _fa\n.p2align 2\n_fa: ret\n.data\n.p2align 3\n_dstart: .quad {words}\n\
                     .globl _gend\n_gend:\n_lend:\n"
                ),
            )
        };
        let neighbour = t.cc_for(
            "arm64-apple-macos11",
            "b.s",
            ".text\n.globl _fb\n.p2align 2\n_fb: ret\n.data\n.p2align 3\n.globl _bstart\n_bstart:\n_bl: .quad 7\n",
        );
        let a = changed("1");
        let inputs = |a: &'_ std::path::Path| -> Vec<std::path::PathBuf> {
            if changed_last { vec![neighbour.clone(), a.to_owned()] } else { vec![a.to_owned(), neighbour.clone()] }
        };
        link(&t, &refs(&inputs(&a)), false);
        let a = changed("2, 3");
        let log = link(&t, &refs(&inputs(&a)), false);
        // Where the neighbour starts, nothing tells whose local `_lend` is.
        assert_eq!(log.contains("patch-link:"), changed_last, "{log}");
        link(&t, &refs(&inputs(&a)), true);
        let (patched, fresh) = (symbols(&t, "out"), symbols(&t, "fresh/out"));
        let values = |symbols: &[Symbol], name: &str| -> Vec<u64> {
            (symbols.iter())
                .filter(|symbol| symbol.name == name && symbol.n_type & 0xe0 == 0)
                .map(|s| s.n_value)
                .collect()
        };
        for name in ["_gend", "_lend", "_dstart", "_bstart", "_bl"] {
            let (patched, fresh) = (values(&patched, name), values(&fresh, name));
            assert_eq!((patched.len(), fresh.len()), (1, 1), "{changed_last} {name}: {patched:x?} {fresh:x?}");
        }
        let gend = values(&patched, "_gend")[0];
        let dstart = values(&patched, "_dstart")[0];
        assert_eq!(gend, dstart + 16, "{changed_last}");
    }
}

/// Each patch of an object kept the local label at the end of its old code,
/// where the next object's starts, beside the one it wrote; and one after an
/// unchanged object went with the changed object that starts there. The same
/// for a label in an empty section.
#[test]
fn patches_neither_keep_nor_drop_local_labels_between_objects() {
    bald_test_support_host_tools::skip_unless!(have_tools());
    let code = |name: &str, value: &str, tail: &str| {
        format!(".text\n.globl {name}\n.p2align 2\n{name}: mov w0, #{value}\n ret\n{tail}.subsections_via_symbols\n")
    };
    let empty = ".section __DATA,__foo\n_empty:\n";
    for (first, second, patched) in [
        (["_aend:\n", "_aend:\n", ""], [""; 3], false),
        ([""; 3], ["", "", "_bend:\n"], true),
        (["_aend:\n"; 3], ["", "_bend:\n", ""], false),
        ([empty, empty, ""], [""; 3], false),
        ([""; 3], ["_blocal: nop\n", "_blocal: nop\n", ""], true),
    ] {
        let t = Md::new();
        std::fs::create_dir(t.path("fresh")).unwrap();
        for step in 0..3 {
            let object = |name: &str, tail: &str, edited: bool| {
                let value = if edited { step.to_string() } else { "9".to_owned() };
                t.cc_for("arm64-apple-macos11", &format!("{name}.s"), &code(&format!("_f{name}"), &value, tail))
            };
            let edits_first = first != [first[0]; 3] || second == [second[0]; 3];
            let inputs = [object("a", first[step], edits_first), object("b", second[step], !edits_first)];
            let log = link(&t, &refs(&inputs), false);
            assert!(step == 0 || !patched || log.contains("patch-link:"), "{first:?} {second:?} {step}: {log}");
            link(&t, &refs(&inputs), true);
            let names = |path| {
                let mut names: Vec<_> = symbols(&t, path).into_iter().map(|symbol| symbol.name).collect();
                names.sort_unstable();
                names
            };
            assert_eq!(names("out"), names("fresh/out"), "{first:?} {second:?} {step}: {log}");
        }
    }
}

/// A label on a losing weak copy, or on a repeated string, names the copy the
/// image keeps, which may be another object's: a patch of that object dropped
/// the label, and one of the label's own object kept the old entry.
#[test]
fn patches_neither_keep_nor_drop_labels_of_losing_copies() {
    bald_test_support_host_tools::skip_unless!(have_tools());
    let weak = (
        ".data\n.p2align 2\n.globl _w\n_w: .long 77\n",
        ".data\n.p2align 2\n",
        ".globl _w\n.weak_definition _w\n_w: .long 3\n",
    );
    let string = (".cstring\n_kept: .asciz \"hello\"\n", ".cstring\n", ".asciz \"hello\"\n");
    let (label, extra) = ("_label: ", "_extra: nop\n");
    for (first, before, copy) in [weak, string] {
        // Each step's label on the second object's copy, and code after each object's function.
        for (labels, first_code, second_code, patched) in [
            ([label; 3], ["", extra, extra], [""; 3], false),
            ([label, "", ""], [""; 3], [""; 3], false),
            ([""; 3], ["", extra, ""], [""; 3], true),
            // The first patch gives the second object a string of its own there.
            ([""; 3], [""; 3], ["", extra, ""], true),
        ] {
            let t = Md::new();
            std::fs::create_dir(t.path("fresh")).unwrap();
            for step in 0..3 {
                let object = |name: &str, code: &str, data: &str| {
                    let source = format!(
                        ".text\n.globl _f{name}\n.p2align 2\n_f{name}: ret\n{code}{data}.subsections_via_symbols\n"
                    );
                    t.cc_for("arm64-apple-macos11", &format!("{name}.s"), &source)
                };
                let inputs = [
                    object("a", first_code[step], first),
                    object("b", second_code[step], &format!("{before}{}{copy}", labels[step])),
                ];
                let log = link(&t, &refs(&inputs), false);
                assert!(step != 1 || !patched || log.contains("patch-link:"), "{log}");
                link(&t, &refs(&inputs), true);
                let names = |path| {
                    let mut names: Vec<_> = symbols(&t, path).into_iter().map(|symbol| symbol.name).collect();
                    names.sort_unstable();
                    names
                };
                assert_eq!(names("out"), names("fresh/out"), "{copy:?} {labels:?} {step}: {log}");
            }
        }
    }
}

/// [`link`] with `extra` flags after the dylib's.
fn link_flags(t: &Md, inputs: &[&std::path::Path], extra: &[&str], cold: bool) -> String {
    let mut command = bald_test_support_macho::macho::link_command();
    command
        .args(bald_test_support_incremental::SERIAL_INCREMENTAL)
        .args(bald_test_support_incremental::dylib_args("arm64", "11", "/symtab"))
        .args(extra)
        .args(inputs);
    crate::link_edit(t, &mut command, cold)
}

/// A patch that moves a function leaves a thunk, which keeps its global,
/// where the function was. When a later patch re-places the object laid
/// out just before it, the thunk sits at that object's old end, which only
/// unchanged atoms marked as another object's: the global was dropped, and
/// the export trie named an address no symbol had.
#[test]
fn thunks_keep_their_globals_when_the_object_before_them_changes() {
    bald_test_support_host_tools::skip_unless!(have_tools());
    let t = Md::new();
    std::fs::create_dir(t.path("fresh")).unwrap();
    let compile = |name: &str, source: &str| {
        t.compile(&["clang", "-target", "arm64-apple-macos11"], name, source, &["-O1", "-fno-stack-protector"])
    };
    let a = compile("a.c", "__attribute__((noinline)) long ea(void) { return 1; }\n");
    let c = compile("c.c", "int f(int);\n__attribute__((noinline)) long ec(void) { return f(41); }\n");
    let b = compile("b.c", "__attribute__((noinline)) int f(int x) { return x + 1; }\n");
    link(&t, &[&a, &b, &c], false);
    // `f` outgrows its slot and moves, leaving a thunk.
    let b = compile(
        "b.c",
        "__attribute__((noinline)) int f(int x) { volatile int a[64]; for (int i = 0; i < 64; i++) a[i] = i ^ x;\n\
         int s = 0; for (int i = 0; i < 64; i += 3) s += a[i] * (i + 1); return x + 1 + (s & 0) + a[0] - (0 ^ x); }\n",
    );
    let log = link(&t, &[&a, &b, &c], false);
    assert!(log.contains("patch-"), "{log}");
    let a = compile(
        "a.c",
        "long g(void);\n__attribute__((noinline)) long ea(void) { return g() + 2; }\nlong g(void) { return 3; }\n",
    );
    let log = link(&t, &[&a, &b, &c], false);
    assert!(log.contains("patch-link:"), "{log}");
    let external = |path| -> usize {
        symbols(&t, path).into_iter().filter(|symbol| symbol.name == "_f" && symbol.n_type & 0x01 != 0).count()
    };
    assert_eq!(external("out"), 1, "the thunk's global `_f` is gone");
}

/// Exporting every global keeps what the image defines, not its imports:
/// with -dead_strip, a patch that leaves `maybe` reached only by a dead
/// hidden function kept its bind, which a full link drops.
#[test]
fn dead_strip_patches_drop_imports_only_dead_code_used() {
    bald_test_support_host_tools::skip_unless!(have_tools());
    let t = Md::new();
    std::fs::create_dir(t.path("fresh")).unwrap();
    let compile = |call: &str| {
        t.compile(
            &["clang", "-target", "arm64-apple-macos11"],
            "a.c",
            &format!(
                "long maybe(long);\n__attribute__((visibility(\"hidden\"), noinline)) long h(int x) {{ return maybe(x) + 1; }}\n\
                 __attribute__((noinline)) long ea(int x) {{ return {call}; }}\n"
            ),
            &["-O1"],
        )
    };
    let flags = ["-dead_strip", "-U", "_maybe"];
    link_flags(&t, &[&compile("h(x) + 5")], &flags, false);
    let object = compile("x + 6");
    link_flags(&t, &[&object], &flags, false);
    link_flags(&t, &[&object], &flags, true);
    let undefined = |path| -> Vec<String> {
        let mut names: Vec<String> = (symbols(&t, path).into_iter())
            .filter(|s| s.n_type & 0x0e == 0 && s.n_type & 0xe0 == 0)
            .map(|s| s.name)
            .collect();
        names.sort();
        names
    };
    assert_eq!(undefined("out"), undefined("fresh/out"));
}

fn named(t: &Md, name: &str) -> usize {
    symbols(t, "out").into_iter().filter(|symbol| symbol.name == name && symbol.n_type & 0xe0 == 0).count()
}

/// An unchanged object's global label at its atom's end is where the next,
/// changed object's atom started: when that atom moved, the label was taken
/// for the changed object's and dropped.
#[test]
fn patches_keep_an_unchanged_end_label_where_a_changed_atom_started() {
    bald_test_support_host_tools::skip_unless!(have_tools());
    let t = Md::new();
    let assemble =
        |name: &str, source: &str| t.compile(&["clang", "-target", "arm64-apple-macos11"], name, source, &[]);
    let b = assemble(
        "b.s",
        ".text\n.globl _fb\n.p2align 2\n_fb: ret\n.data\n.p2align 3\n.globl _bstart\n_bstart: .quad 7\n.globl _gend\n_gend:\n.subsections_via_symbols\n",
    );
    let a = |value: &str| {
        assemble(
            "a.s",
            &format!(
                ".text\n.globl _fa\n.p2align 2\n_fa: ret\n.data\n.p2align 3\n.globl _adata\n_adata: .quad {value}\n.subsections_via_symbols\n"
            ),
        )
    };
    link(&t, &[&b, &a("1")], false);
    // _adata grows from 8 to 16 bytes and moves.
    let log = link(&t, &[&b, &a("3, 4")], false);
    assert!(log.contains("patch-link:"), "{log}");
    assert_eq!(named(&t, "_gend"), 1, "the unchanged end label `_gend` is gone");
}

/// A tentative definition of an unchanged object that the linker placed
/// right after a changed object's atom lost its symbol in a patch.
#[test]
fn patches_keep_an_unchanged_objects_common_after_a_changed_atom() {
    bald_test_support_host_tools::skip_unless!(have_tools());
    let t = Md::new();
    let compile = |name: &str, source: &str| {
        t.compile(&["clang", "-target", "arm64-apple-macos11"], name, source, &["-O1", "-fcommon", "-w"])
    };
    let a = compile(
        "a.c",
        "void eb(void);\n__attribute__((visibility(\"hidden\"))) long hc[6];\nlong ea(void) { hc[1] = 3; eb(); return hc[1]; }\n",
    );
    let b = |extra: &str, body: &str| {
        compile("b.c", &format!("long zz[1] = {{0}};\n{extra}\nlong sink;\nvoid eb(void) {{ sink = 1; {body} }}\n"))
    };
    link(&t, &[&a, &b("", "")], false);
    let log = link(&t, &[&a, &b("long more(long x) { return x * 7 + 1; }", "sink = more(sink);")], false);
    assert!(log.contains("patch-link:"), "{log}");
    assert_eq!(named(&t, "_hc"), 1, "the common `_hc` is gone");
}

/// A common beside a changed atom is no atom's label. A patch dropped its
/// symbol when it also changed the common's object, as if it wrote it
/// afresh, and that of its alias whichever object changed.
#[test]
fn patches_keep_the_symbols_of_commons_their_objects_declare() {
    bald_test_support_host_tools::skip_unless!(have_tools());
    let t = Md::new();
    std::fs::create_dir(t.path("fresh")).unwrap();
    let compile = |name: &str, source: &str| {
        t.compile(&["clang", "-target", "arm64-apple-macos11"], name, source, &["-O1", "-fno-common"])
    };
    let edits = [
        ("int f(void) { return 1; }", "int g(void) { return 2; }"),
        (
            "int f(void) { return 1; }\nint h(void) { return 4; }",
            "int g(void) { return 2; }\nint k(void) { return 5; }",
        ),
        (
            "int f(void) { return 1; }\nint m(void) { return 6; }",
            "int g(void) { return 2; }\nint k(void) { return 5; }",
        ),
    ];
    for (step, (first, second)) in edits.into_iter().enumerate() {
        let first = compile("a.c", &format!("long s;\n{first}\n"));
        let second = compile("b.c", &format!("__attribute__((common)) long c0;\n{second}\n"));
        let log = link_with(&t, &[&first, &second], &["-alias", "_c0", "_zz"], false);
        assert!(step == 0 || log.contains("patch-link:"), "{log}");
        let table = symbols(&t, "out");
        let value = |name: &str| table.iter().find(|symbol| symbol.name == name).map(|symbol| symbol.n_value);
        assert!(value("_c0").is_some(), "{step}: no _c0");
        assert_eq!(value("_zz"), value("_c0"), "{step}");
    }
}

/// An edited object under a new name, as build tools hash them, still owns
/// its commons: their `N_GSYM`s went by the new name, which no old group had.
#[test]
fn renamed_objects_keep_owned_commons_in_the_debug_map() {
    bald_test_support_host_tools::skip_unless!(have_tools());
    let t = Md::new();
    std::fs::create_dir(t.path("fresh")).unwrap();
    let compile = |name: &str, source: &str| {
        t.compile(&["clang", "-target", "arm64-apple-macos11"], name, source, &["-g", "-O1", "-fcommon"])
    };
    let other = compile("b.c", "int k(void) { return 1; }\n");
    let object = compile("a1.c", "long gc;\nint fa(void) { return 1; }\n");
    link(&t, &[&object, &other], false);
    std::fs::remove_file(&object).unwrap();
    let object = compile("a2.c", "long gc;\nint fa(void) { return 1; }\nint fb(void) { return 2; }\n");
    let log = link(&t, &[&object, &other], false);
    assert!(log.contains("patch-link:"), "{log}");
    let owned = symbols(&t, "out").iter().filter(|symbol| symbol.n_type == N_GSYM && symbol.name == "_gc").count();
    assert_eq!(owned, 1);
}

/// Flat lookup binds a library's own thread-local by name, so its pointer's
/// slot names it in the indirect table.
#[test]
fn flat_namespace_thread_pointers_name_their_variable() {
    bald_test_support_host_tools::skip_unless!(have_tools());
    let t = Md::new();
    std::fs::create_dir(t.path("fresh")).unwrap();
    let source = "__thread long tv = 5;\nlong f(void) { return tv++; }\n";
    let object = t.compile(&["clang", "-target", "arm64-apple-macos11"], "a.c", source, &["-O1"]);
    std::fs::write(
        t.path("tlv.tbd"),
        "--- !tapi-tbd\ntbd-version: 4\ntargets: [ arm64-macos ]\ninstall-name: '/x/tlv.dylib'\nexports:\n  \
         - targets: [ arm64-macos ]\n    symbols: [ __tlv_bootstrap, dyld_stub_binder ]\n...\n",
    )
    .unwrap();
    let library = t.path("tlv.tbd");
    link_with(&t, &[&object, &library], &["-flat_namespace"], true);
    let dump = std::process::Command::new("llvm-objdump")
        .args(["--macho", "--indirect-symbols"])
        .arg(t.path("fresh/out"))
        .output()
        .unwrap();
    let dump = String::from_utf8(dump.stdout).unwrap();
    let slots = dump.split("__thread_ptrs)").nth(1).expect("no __thread_ptrs slots");
    let slots = slots.split("Indirect symbols for").next().unwrap();
    assert!(slots.contains("_tv") && !slots.contains("LOCAL"), "{dump}");
}

/// A flat image with no undefined symbol says so in its header: a patch that
/// added the first import left the flag set.
#[test]
fn a_patch_that_imports_from_a_flat_image_clears_its_noundefs_flag() {
    bald_test_support_host_tools::skip_unless!(have_tools());
    let t = Md::new();
    std::fs::create_dir(t.path("fresh")).unwrap();
    std::fs::write(
        t.path("ext.tbd"),
        "--- !tapi-tbd\ntbd-version: 4\ntargets: [ arm64-macos ]\ninstall-name: '/x/ext.dylib'\nexports:\n  \
         - targets: [ arm64-macos ]\n    symbols: [ _ext, dyld_stub_binder ]\n...\n",
    )
    .unwrap();
    let library = t.path("ext.tbd");
    let flags = |path| std::fs::read(t.path(path)).unwrap()[24] & 1;
    for (source, noundefs) in
        [("long f(void) { return 1; }\n", 1), ("long ext(void);\nlong f(void) { return ext() + 1; }\n", 0)]
    {
        let object = t.compile(&["clang", "-target", "arm64-apple-macos11"], "a.c", source, &["-O1"]);
        let log = link_with(&t, &[&object, &library], &["-flat_namespace"], false);
        assert!(noundefs == 1 || log.contains("patch-link:"), "{log}");
        link_with(&t, &[&object, &library], &["-flat_namespace"], true);
        assert_eq!((flags("out"), flags("fresh/out")), (noundefs, noundefs), "{log}");
    }
}

/// Flat lookup binds references to a dylib's own exports by name. An edit
/// that exports a function, or hides one, changes how an unchanged caller
/// reaches it.
#[test]
fn flat_exports_an_edit_adds_or_hides_rebind_unchanged_callers() {
    bald_test_support_host_tools::skip_unless!(have_tools());
    let t = Md::new();
    std::fs::create_dir(t.path("fresh")).unwrap();
    let target = ["clang", "-target", "arm64-apple-macos11"];
    let caller = t.compile(&target, "caller.c", "long f(void);\nlong g(void) { return f() + 1; }\n", &["-O1"]);
    for (visibility, bound) in [("hidden", false), ("default", true), ("hidden", false)] {
        let source = format!("__attribute__((visibility(\"{visibility}\"))) long f(void) {{ return 1; }}\n");
        let callee = t.compile(&target, "callee.c", &source, &["-O1"]);
        let options = ["-flat_namespace", "-undefined", "dynamic_lookup", "-fixup_chains"];
        let log = link_with(&t, &[&caller, &callee], &options, false);
        let image = std::fs::read(t.path("out")).unwrap();
        let imports = bald_test_support_macho::image::chained_imports(&image);
        assert_eq!(imports.iter().any(|(name, _)| name == "_f"), bound, "{visibility}: {imports:?} {log}");
    }
}

/// An old local absolute symbol names no object, so a patch could not drop
/// it: each one added another copy, and one the source lost stayed.
#[test]
fn local_absolute_symbols_are_not_duplicated_by_relinks() {
    bald_test_support_host_tools::skip_unless!(have_tools());
    let t = Md::new();
    std::fs::create_dir(t.path("fresh")).unwrap();
    let relink = |absolute: &str, value: u32| {
        let source = format!("{absolute}.text\n.globl _f\n.p2align 2\n_f: mov w0, #{value}\nret\n");
        link(&t, &[&t.cc_for("arm64-apple-macos11", "a.s", &source)], false);
        named(&t, "_size")
    };
    for value in 1..4 {
        assert_eq!(relink("_size = 64\n", value), 1, "{value}");
    }
    assert_eq!(relink("", 4), 0);
}

/// An object that gains debug information may own a common's `N_GSYM`, which
/// a patch left out.
#[test]
fn objects_gaining_debug_information_list_their_commons() {
    bald_test_support_host_tools::skip_unless!(have_tools());
    let t = Md::new();
    std::fs::create_dir(t.path("fresh")).unwrap();
    for flags in [&["-O1", "-fcommon"][..], &["-O1", "-fcommon", "-g"]] {
        let source = "int gc;\nint fa(int x) { return x + gc; }\n";
        let object = t.compile(&["clang", "-target", "arm64-apple-macos11"], "a.c", source, flags);
        link(&t, &[&object], false);
        link(&t, &[&object], true);
        let commons = |path| symbols(&t, path).iter().filter(|s| s.n_type == N_GSYM && s.name == "_gc").count();
        assert_eq!(commons("out"), commons("fresh/out"), "{flags:?}");
    }
}

/// An object `-r` wrote brings the debug-map groups of the objects it holds.
/// A patch dropped only a group named by the changed object's own path, so it
/// kept those beside the new ones: dsymutil read the stale copies.
#[test]
fn patches_replace_the_debug_maps_an_object_forwards() {
    bald_test_support_host_tools::skip_unless!(have_tools());
    let t = Md::new();
    std::fs::create_dir(t.path("fresh")).unwrap();
    let compile = |name: &str, source: &str| {
        t.compile(&["clang", "-target", "arm64-apple-macos11"], name, source, &["-g", "-O1"])
    };
    let main = compile("m.c", "int fa(int), fb(int);\nint fm(int x) { return fa(x) + fb(x); }\n");
    let second = compile("b.c", "int fb(int x) { return x * 3; }\n");
    let partial = t.path("r.o");
    let maps = |path| -> Vec<(u8, String, u64)> {
        (symbols(&t, path).into_iter())
            .filter(|symbol| [0x24, 0x66].contains(&symbol.n_type) && !symbol.name.is_empty())
            .map(|symbol| (symbol.n_type, symbol.name, if symbol.n_type == 0x24 { 0 } else { symbol.n_value }))
            .collect()
    };
    for source in ["int fa(int x) { return x; }\n", "int fc(void) { return 2; }\nint fa(int x) { return x + 1; }\n"] {
        let first = compile("a.c", source);
        let output = (bald_test_support_macho::macho::link_command().args(["-r", "-o"]))
            .args([&partial, &first, &second])
            .output()
            .unwrap();
        assert!(output.status.success(), "{}", String::from_utf8_lossy(&output.stderr));
        link(&t, &[&main, &partial], false);
        link(&t, &[&main, &partial], true);
        assert_eq!(maps("out"), maps("fresh/out"));
        assert_eq!(maps("out").iter().filter(|(kind, ..)| *kind == 0x66).count(), 3, "{:?}", maps("out"));
    }
    // Without the object, its groups go too.
    let whole = compile("c.c", "int fa(int x) { return x; }\nint fb(int x) { return x; }\n");
    link(&t, &[&main, &whole], false);
    link(&t, &[&main, &whole], true);
    assert_eq!(maps("out"), maps("fresh/out"));
}
