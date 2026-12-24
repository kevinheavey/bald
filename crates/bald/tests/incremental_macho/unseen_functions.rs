//! Relinks of `-dead_strip` executables that lose the last use of a function
//! with a Rust name. An executable does not export those, so no other image
//! can tell whether it holds one that nothing calls.
#![cfg(unix)]

use bald_test_support_macho::image::symbol_table;
use bald_test_support_macho::macho::{Sdk, objdump};

const END: &str = ".subsections_via_symbols\n";
const NEAR: &str = "__RNvCs1_4unit4near";
const FAR: &str = "__RNvCs1_4unit3far";
const DEEP: &str = "__RNvCs1_4unit4deep";

struct Build {
    dir: tempfile::TempDir,
    sdk: Sdk,
    flags: Vec<&'static str>,
}

impl Build {
    fn new(flags: &[&'static str]) -> Self {
        Self { dir: tempfile::tempdir().unwrap(), sdk: Sdk::stand_in(), flags: flags.to_vec() }
    }

    fn compile(&self, name: &str, source: &str) {
        let source = format!(".text\n{source}{END}");
        bald_test_support_incremental::compile_asm(self.dir.path(), "arm64-apple-macos11", name, &source);
    }

    /// The other object, which no edit changes: `far` calls `deep` and `calls`.
    fn far(&self, calls: &str) {
        self.compile(
            "far",
            &format!(
                ".globl {FAR}\n.p2align 2\n{FAR}: bl {DEEP}\n{calls}ret\n.globl {DEEP}\n.p2align 2\n{DEEP}: ret\n\
                 .globl _visible\n.p2align 2\n_visible: ret\n.globl _keep\n.p2align 2\n_keep: b _strlen\n.space 65536\n"
            ),
        );
    }

    /// `main` makes these calls. `near` is always there, called or not.
    fn edit(&self, calls: &[&str], value: u32) {
        let calls: String = calls.iter().map(|name| format!("bl {name}\n")).collect();
        self.compile(
            "edit",
            &format!(
                ".globl _main\n.p2align 2\n_main: bl _keep\n{calls}mov w0, #{value}\nret\n\
                 .globl {NEAR}\n.p2align 2\n{NEAR}: nop\nret\n"
            ),
        );
    }

    /// What other images and dyld see: undefined symbols, and exported ones.
    fn seen(&self, name: &str) -> (Vec<String>, Vec<String>) {
        let path = self.dir.path().join(name);
        let image = std::fs::read(&path).unwrap();
        let mut undefined: Vec<_> =
            symbol_table(&image).into_iter().filter(|s| s.n_type & 0xf == 1).map(|s| s.name).collect();
        undefined.sort();
        let trie = objdump(&["--macho", "--exports-trie"], &path);
        let mut exports: Vec<_> =
            trie.lines().filter_map(|line| line.split_whitespace().nth(1)).map(str::to_owned).collect();
        exports.sort();
        (undefined, exports)
    }

    /// Relink, check what others see against a fresh link, and say whether
    /// the relink was a patch.
    fn relink(&self, what: &str) -> (bool, String) {
        let mut log = String::new();
        for fresh in [true, false] {
            let output = std::process::Command::new(bald_test_support_base::bald_executable())
                .current_dir(self.dir.path())
                .args(bald_test_support_incremental::SERIAL_INCREMENTAL)
                .args(["-arch", "arm64", "-platform_version", "macos", "11", "11", "-dead_strip"])
                .args(&self.flags)
                .args([
                    "-L",
                    self.sdk.lib_dir(),
                    "-lSystem",
                    "edit.o",
                    "far.o",
                    "-o",
                    if fresh { "fresh" } else { "out" },
                ])
                .env("BALD_CACHE", if fresh { "0" } else { "cache" })
                .output()
                .unwrap();
            log = String::from_utf8(output.stderr).unwrap();
            assert!(output.status.success(), "{what}: {log}");
        }
        assert_eq!(self.seen("out"), self.seen("fresh"), "{what}: {log}");
        (log.contains("patch-link:"), log)
    }

    fn history(&self, steps: &[(&str, &[&str], Option<bool>)]) {
        for (index, &(what, calls, patches)) in steps.iter().enumerate() {
            self.edit(calls, index as u32 + 1);
            let (patched, log) = self.relink(what);
            assert!(patches.is_none_or(|patches| patches == patched), "{what}: {log}");
        }
    }
}

#[test]
fn an_unexported_function_that_lost_its_last_use_is_patched() {
    let build = Build::new(&[]);
    build.far("");
    build.history(&[
        ("the first link", &[NEAR, FAR], Some(false)),
        ("one in the edited object", &[FAR], Some(true)),
        ("it comes back", &[NEAR, FAR], Some(true)),
        ("one in the other object, and what it calls", &[NEAR], Some(true)),
        ("only the body changes", &[NEAR], Some(true)),
        ("what it calls comes back", &[NEAR, DEEP], Some(true)),
        ("all go", &[], Some(true)),
        ("all come back", &[FAR, NEAR], Some(true)),
    ]);
}

/// The image keeps the dead function, so what others can see must not
/// depend on it: not when it dies, and not when a later edit drops the last
/// other use.
#[test]
fn a_dead_function_keeps_no_export_or_import() {
    for (kept, name) in [("bl _visible\n", "_visible"), ("bl _puts\n", "_puts")] {
        let build = Build::new(&[]);
        build.far(kept);
        build.history(&[
            ("the first link", &[FAR], Some(false)),
            ("the function and what it alone kept go", &[], Some(false)),
            ("back", &[FAR, name], None),
            ("only the function goes", &[name], Some(true)),
            ("only the body changes", &[name], Some(true)),
            ("then what it kept", &[], Some(false)),
        ]);
    }
}

/// Neither has been shown to be without effect.
#[test]
fn an_unlisted_or_weak_function_that_lost_its_last_use_links_in_full() {
    let build = Build::new(&["-exported_symbol", "_main", "-exported_symbol", "_visible"]);
    build.far("");
    build.edit(&[FAR], 1);
    build.relink("the first link");
    build.edit(&[], 2);
    let (patched, log) = build.relink("an export list without it");
    assert!(!patched && log.contains("is no longer reached"), "{log}");
    let build = Build::new(&[]);
    build.far("");
    let weak = |calls: &str, value: u32| {
        build.compile(
            "edit",
            &format!(
                ".globl _main\n.p2align 2\n_main: bl _keep\n{calls}mov w0, #{value}\nret\n\
                 .globl {NEAR}\n.weak_definition {NEAR}\n.p2align 2\n{NEAR}: ret\n"
            ),
        );
    };
    weak(&format!("bl {NEAR}\n"), 1);
    build.relink("the first link");
    weak("", 2);
    let (patched, log) = build.relink("a weak definition");
    assert!(!patched && log.contains("is no longer reached"), "{log}");
}

/// Under `-export_dynamic` they are exported as any other global: a patch
/// adds one's export with it, and none dies while its object defines it.
#[test]
fn an_executable_that_exports_every_name_is_patched() {
    let build = Build::new(&["-export_dynamic"]);
    build.far("");
    build.history(&[
        ("the first link", &[NEAR, FAR], Some(false)),
        ("only the body changes", &[NEAR, FAR], Some(true)),
        ("both lose their last use", &[], Some(true)),
        ("and get it back", &[FAR, NEAR], Some(true)),
    ]);
    assert!(build.seen("out").1.iter().any(|name| name == FAR), "{:?}", build.seen("out").1);
    const NEW: &str = "__RNvCs1_4unit5added";
    for (what, more) in [
        (
            "a Rust and a C function are added",
            format!(".globl {NEW}\n.p2align 2\n{NEW}: ret\n.globl _added\n_added: ret\n"),
        ),
        ("one of them goes", ".globl _added\n.p2align 2\n_added: ret\n".into()),
    ] {
        build.compile(
            "edit",
            &format!(
                ".globl _main\n.p2align 2\n_main: bl _keep\nmov w0, #9\nret\n\
                 .globl {NEAR}\n.p2align 2\n{NEAR}: nop\nret\n{more}"
            ),
        );
        let (patched, log) = build.relink(what);
        assert!(patched, "{what}: {log}");
        let exports = build.seen("out").1;
        assert_eq!(exports.iter().any(|name| name == NEW), more.contains(NEW), "{what}: {exports:?}");
    }
}

/// The option alone changes what is exported, so a link that gains or loses
/// it is no edit of the last one.
#[test]
fn a_change_of_what_is_exported_links_in_full() {
    let mut build = Build::new(&[]);
    build.far("");
    build.edit(&[NEAR, FAR], 1);
    build.relink("the first link");
    for flags in [&["-export_dynamic"][..], &[]] {
        build.flags = flags.to_vec();
        let (patched, log) = build.relink("another option");
        assert!(!patched, "{log}");
        build.edit(&[NEAR, FAR], 2 + flags.len() as u32);
        assert!(build.relink("an edit").0);
    }
}
