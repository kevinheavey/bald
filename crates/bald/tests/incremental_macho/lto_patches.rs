//! Relinks of links that bitcode takes part in.
#![cfg(unix)]

use bald_test_support_macho::image::symbol_table;
use bald_test_support_macho::macho::{Md, link_command};
use std::collections::BTreeSet;

/// An LTO link strips native code without `-dead_strip`, so a relink that patches
/// it must too, and code an edit brings back may call bitcode that LTO dropped.
#[test]
fn a_patched_lto_link_keeps_the_native_code_a_full_link_keeps() {
    let Some(t) = Md::with_tools() else { return };
    std::fs::create_dir(t.path("fresh")).unwrap();
    for arch in ["arm64", "x86_64"] {
        let target = format!("{arch}-apple-macos14");
        let compiler = ["clang", "-target", target.as_str()];
        let bitcode = "int g(int);\nint ir(int x) { return x * 9; }\nint start(int x) { return g(x); }\n";
        for lto in ["-flto=full", "-flto=thin"] {
            let ir = t.compile(&compiler, "ir.c", bitcode, &["-O1", lto]);
            let _ = std::fs::remove_dir_all(t.path("cache"));
            for (step, (what, dead, live)) in [
                ("the first link", 1, "x + 1"),
                ("a live body", 1, "x + 2"),
                ("a dead body", 2, "x + 2"),
                ("dead code comes to life", 2, "dead(x)"),
                ("its body", 3, "dead(x)"),
                ("live code dies", 3, "x + 3"),
            ]
            .into_iter()
            .enumerate()
            {
                let native = format!(
                    "int ir(int);\n__attribute__((noinline)) int dead(int x) {{ return ir(x) + {dead}; }}\n\
                     int g(int x) {{ return {live}; }}\nint pad[16384] = {{ 1 }};\n"
                );
                let native = t.compile(&compiler, "native.c", &native, &["-O1"]);
                let names = |fresh: bool| {
                    let mut command = link_command();
                    command
                        .args(["--incremental", "--stats", "--no-fork"])
                        .args(bald_test_support_incremental::dylib_args(arch, "14", "/program"))
                        .args(["-exported_symbol", "_start"])
                        .args([&ir, &native]);
                    let log = crate::link_edit(&t, &mut command, fresh);
                    let image = std::fs::read(t.path(if fresh { "fresh/out" } else { "out" })).unwrap();
                    (symbol_table(&image).into_iter().map(|symbol| symbol.name).collect::<BTreeSet<_>>(), log)
                };
                let (patched, log) = names(false);
                let (fresh, _) = names(true);
                assert_eq!(patched, fresh, "{arch} {lto} {what}: {log}");
                for name in ["_dead", "_ir"] {
                    assert_eq!(fresh.contains(name), live == "dead(x)", "{arch} {lto} {what}: {name}");
                }
                if matches!(step, 1 | 2 | 4) {
                    assert!(log.contains("patch-link:"), "{arch} {lto} {what}: {log}");
                }
            }
        }
    }
}
