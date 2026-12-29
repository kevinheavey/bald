// Mach-O patch links are recorded on Unix only (bald_macho_driver: record_patch).
//! A static executable has no loader: no fixups, no dynamic symbol table
//! and no data-in-code table. A patch keeps it so, and its pointers hold
//! their targets' addresses as a full link writes them.
use bald_test_support_macho::image::{load_commands, read_at_vmaddr, symbol_table};
use bald_test_support_macho::macho::{Md, have_tools};

fn command(t: &Md, arch: &str, extra: &[&str]) -> std::process::Command {
    let mut command = std::process::Command::new(env!("CARGO_BIN_EXE_bald"));
    command
        .args(["--no-fork", "--stats", "--incremental", "-static", "-arch", arch, "-e", "_entry"])
        .args(extra)
        .args(["-platform_version", "macos", "11", "11"])
        .arg(t.path("fixed.o"))
        .arg(t.path("edit.o"));
    command
}

#[test]
fn static_executables_patch_and_keep_absolute_pointers() {
    bald_test_support_host_tools::skip_unless!(have_tools());
    for (arch, triple, nop) in [("arm64", "arm64-apple-macos11", "nop"), ("x86_64", "x86_64-apple-macos11", "nop")] {
        let t = Md::new();
        std::fs::create_dir(t.path("fresh")).unwrap();
        t.cc_for(
            triple,
            "fixed.s",
            ".text\n.globl _entry\n_entry: ret\n.data\n.globl _table\n.p2align 3\n_table: .quad _target\n.quad _entry\n\
             .subsections_via_symbols\n",
        );
        for (step, nops) in [0, 1, 1, 300, 2].into_iter().enumerate() {
            let stored = step as u64 + 1;
            t.cc_for(
                triple,
                "edit.s",
                &format!(
                    ".text\n.globl _target\n_target:\n{}ret\n.data\n.globl _value\n.p2align 3\n_value: .quad {stored}\n\
                     .quad _target\n.subsections_via_symbols\n",
                    format!("{nop}\n").repeat(nops)
                ),
            );
            let log = crate::link_edit(&t, &mut command(&t, arch, &[]), false);
            if step > 0 {
                assert!(log.contains("patch-link"), "{arch} {step}: {log}");
            }
            crate::link_edit(&t, &mut command(&t, arch, &[]), true);
            let patched = std::fs::read(t.path("out")).unwrap();
            let fresh = std::fs::read(t.path("fresh/out")).unwrap();
            let commands = |image: &[u8]| load_commands(image).iter().map(|c| c.cmd).collect::<Vec<_>>();
            assert_eq!(commands(&patched), commands(&fresh), "{arch} {step}");
            for image in [&patched, &fresh] {
                let address = |name: &str| symbol_table(image).iter().find(|s| s.name == name).unwrap().n_value;
                let quad = |at: u64| u64::from_le_bytes(read_at_vmaddr(image, at, 8).unwrap().try_into().unwrap());
                let (table, target, entry, value) =
                    (address("_table"), address("_target"), address("_entry"), address("_value"));
                assert_eq!((quad(table), quad(table + 8)), (target, entry), "{arch} {step}");
                assert_eq!((quad(value), quad(value + 8)), (stored, target), "{arch} {step}");
                let code = read_at_vmaddr(image, target, nops + 1).unwrap();
                let fresh_target = symbol_table(&fresh).iter().find(|s| s.name == "_target").unwrap().n_value;
                assert_eq!(code, read_at_vmaddr(&fresh, fresh_target, nops + 1).unwrap(), "{arch} {step}");
            }
        }
    }
}

/// Without -dead_strip, -why_live is ignored with a warning, which an
/// unchanged relink repeats without linking in full.
#[test]
fn an_ignored_why_live_leaves_relinks_incremental() {
    bald_test_support_host_tools::skip_unless!(have_tools());
    let t = Md::new();
    std::fs::create_dir(t.path("fresh")).unwrap();
    t.cc_for("arm64-apple-macos11", "fixed.s", ".text\n.globl _entry\n_entry: b _target\n");
    t.cc_for("arm64-apple-macos11", "edit.s", ".text\n.globl _target\n_target: ret\n");
    let why = ["-why_live", "_entry"];
    let first = crate::link_edit(&t, &mut command(&t, "arm64", &why), false);
    assert!(first.contains("-why_live has no effect without -dead_strip"), "{first}");
    let again = crate::link_edit(&t, &mut command(&t, "arm64", &why), false);
    assert!(again.contains("null-link"), "{again}");
    assert!(again.contains("-why_live has no effect without -dead_strip"), "{again}");
    t.cc_for("arm64-apple-macos11", "edit.s", ".text\n.globl _target\n_target: nop\nret\n");
    let edited = crate::link_edit(&t, &mut command(&t, "arm64", &why), false);
    assert!(edited.contains("patch-link"), "{edited}");
    // Coalesced weak copies give the full link no report either, which a
    // null link would not repeat.
    let weak = ".globl _target\n.weak_definition _target\n_target: ret\n";
    for file in ["fixed.s", "edit.s"] {
        let entry = if file == "fixed.s" { ".globl _entry\n_entry: b _target\n" } else { "" };
        t.cc_for("arm64-apple-macos11", file, &format!(".text\n{entry}{weak}.subsections_via_symbols\n"));
    }
    let coalesced = crate::link_edit(&t, &mut command(&t, "arm64", &why), false);
    assert!(coalesced.contains("-why_live has no effect without -dead_strip"), "{coalesced}");
    assert!(!coalesced.contains("_entry from"), "{coalesced}");
}
