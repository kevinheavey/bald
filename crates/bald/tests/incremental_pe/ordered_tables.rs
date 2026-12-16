//! Patches that lay a `$`-grouped table out again keep what a fresh link
//! would hold: no null inside the loader's TLS callback array, and no loss of
//! the linker's own entries between a registry's pieces.
use crate::support::{coff_imports, link_retained};
use bald_test_support_host_tools::skip_unless;
use bald_test_support_pe::pe::{P, has, pe_section_bytes, tools};
use std::process::Command;

/// The loader stops at the first null TLS callback, so a shrunken entry may
/// not keep its old slot as a CRT initializer table entry does.
#[test]
fn removing_a_tls_callback_leaves_no_null_inside_the_array() {
    skip_unless!(tools());
    for target in ["x86_64-pc-windows-msvc", "aarch64-pc-windows-msvc"] {
        let t = P::new();
        let fixed = t.cc_target(
            target,
            "fixed.s",
            ".text\n.globl entry\nentry: ret\n.section .CRT$XLA,\"dr\"\n.quad 0\n.section .CRT$XLZ,\"dr\"\n.quad 0\n",
        );
        let tail = t.cc_target(target, "tail.s", ".section .CRT$XLN,\"dr\"\n.quad entry+12\n");
        for (generation, callbacks) in [[4, 8].as_slice(), &[8], &[4, 8]].into_iter().enumerate() {
            let entries: String = callbacks.iter().map(|at| format!(".quad entry+{at}\n")).collect();
            let changed = t.cc_target(target, "changed.s", &format!(".section .CRT$XLM,\"dr\"\n{entries}"));
            let link = |fresh: bool| {
                let output = link_retained(&t, &[&fixed, &changed, &tail], fresh);
                let log = String::from_utf8(output.stderr).unwrap();
                assert!(output.status.success(), "{target} generation {generation}: {log}");
                log
            };
            let log = link(false);
            if generation > 0 {
                assert!(log.contains("patch-link"), "{target} generation {generation}: {log}");
            }
            link(true);
            let used = (callbacks.len() + 3) * 8;
            let warm = pe_section_bytes(&t.path("warm.exe"), b".CRT");
            let fresh = pe_section_bytes(&t.path("fresh.exe"), b".CRT");
            assert_eq!(&warm[..used], &fresh[..used], "{target} generation {generation}");
            let pointers: Vec<_> = warm[..used].chunks(8).map(|p| p.iter().any(|&b| b != 0)).collect();
            let mut expected = vec![true; callbacks.len() + 3];
            (expected[0], expected[callbacks.len() + 2]) = (false, false);
            assert_eq!(pointers, expected, "{target} generation {generation}: a null inside the callbacks");
        }
    }
}

/// A GNU import library's `.idata$N` pieces form a registry table with the
/// linker's own descriptors among them. A patch that changes another table
/// of the group (a CRT initializer) leaves them all in place.
#[test]
fn crt_changes_keep_imports_between_gnu_import_library_pieces() {
    skip_unless!(tools() && has("x86_64-w64-mingw32-dlltool") && has("llvm-dlltool"));
    let t = P::new();
    let def = |name: &str, dll: &str, exports: &str| {
        std::fs::write(t.path(&format!("{name}.def")), format!("LIBRARY {dll}\nEXPORTS\n{exports}")).unwrap();
    };
    def("k32", "kernel32.dll", "ExitProcess\nGetTickCount\n");
    def("hlp", "hlp.dll", "h7\n");
    let run = |command: &mut Command| assert!(command.current_dir(t.path("")).status().unwrap().success());
    run(Command::new("x86_64-w64-mingw32-dlltool").args(["-d", "k32.def", "-l", "k32.lib"]));
    run(Command::new("llvm-dlltool").args(["-m", "i386:x86-64", "-d", "hlp.def", "-l", "hlp.lib"]));
    let target = "x86_64-pc-windows-msvc";
    let consumer = t.cc_target(
        target,
        "consumer.s",
        ".text\n.globl entry\nentry:\ncallq *__imp_h7(%rip)\ncallq *__imp_GetTickCount(%rip)\n\
         callq *__imp_ExitProcess(%rip)\nret\n.section .CRT$XCA,\"dr\"\n.quad 0\n.section .CRT$XCZ,\"dr\"\n.quad 0\n",
    );
    for (generation, initializers) in [0, 1, 2, 0].into_iter().enumerate() {
        let entries = ".quad entry\n".repeat(initializers);
        let changed = t.cc_target(
            target,
            "changed.s",
            &format!(".data\n.long {generation}\n.section .CRT$XCU,\"dr\"\n{entries}"),
        );
        let link = |fresh: bool| {
            let output = link_retained(&t, &[&consumer, &changed, &t.path("k32.lib"), &t.path("hlp.lib")], fresh);
            let log = String::from_utf8(output.stderr).unwrap();
            assert!(output.status.success(), "generation {generation}: {log}");
            log
        };
        let log = link(false);
        // The first initializer is the edit that used to lose the import.
        if generation == 1 {
            assert!(log.contains("patch-link"), "generation {generation}: {log}");
        }
        link(true);
        let [warm, fresh] = coff_imports(&t, |report| {
            report
                .lines()
                .filter(|line| line.contains("Name:") || line.contains("Symbol:"))
                .collect::<Vec<_>>()
                .join("\n")
        });
        assert!(warm.contains("hlp.dll") && warm.contains("h7"), "generation {generation}: {warm}");
        assert_eq!(warm, fresh, "generation {generation}");
    }
}
