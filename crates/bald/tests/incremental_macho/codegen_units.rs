//! Relinks after rustc replaced some codegen units: objects that come and go.
use bald_test_support_drivers::CheckedCommand;
use bald_test_support_macho::image::symbol_table;
use bald_test_support_macho::macho::{Md, have_tools, llvm_tool};
use std::path::PathBuf;

const UNIT: &str = ".subsections_via_symbols\n.text\n";

fn defines(t: &Md, path: &str) -> Vec<(String, u8)> {
    let image = bald_test_support_incremental::read_output(t.path(path)).unwrap();
    let mut symbols: Vec<_> = (symbol_table(&image).into_iter())
        .filter(|symbol| symbol.n_type & 0xe0 == 0)
        .map(|symbol| (symbol.name, symbol.n_type))
        .collect();
    symbols.sort();
    symbols
}

/// rustc writes the units an edit changes under new names. When none of the
/// new ones makes a demand on an archive that an old one did, the link still
/// loads the same members if another member makes it. Without one it does
/// not, and the member has to go; and a new demand can load another member.
#[test]
fn replaced_units_may_drop_a_demand_an_archive_member_still_makes() {
    bald_test_support_host_tools::skip_unless!(have_tools());
    let t = Md::new();
    std::fs::create_dir(t.path("fresh")).unwrap();
    let clang = ["clang", "-target", "arm64-apple-macos11"];
    let member = |name: &str, body: &str| {
        t.compile(
            &clang,
            name,
            &format!("{UNIT}.globl _{0}\n.p2align 2\n_{0}: {body}ret\n", &name[..name.len() - 2]),
            &[],
        )
    };
    let members =
        [member("bridge.s", "bl _shared\n"), member("shared.s", ""), member("alone.s", ""), member("other.s", "")];
    let archive = t.path("libunits.a");
    llvm_tool("llvm-ar").arg("rcs").arg(&archive).args(&members).checked_output();
    let pad = t.compile(&clang, "pad.s", ".text\n.space 65536\n", &[]);
    let object = |id: &str, name: &str, body: &str| -> PathBuf {
        let source = format!("{UNIT}.globl _{name}\n.p2align 2\n_{name}: {body}ret\n");
        let path = t.path(&format!("krate-0123456789abcdef.{id:0>25}.rcgu.o"));
        std::fs::rename(t.compile(&clang, "unit.s", &source, &[]), &path).unwrap();
        path
    };
    let unit = |id: &str, calls: &[&str], value: u32| {
        let calls: String = calls.iter().map(|name| format!("bl _{name}\n")).collect();
        object(id, "ea", &format!("{calls}mov w0, #{value}\n"))
    };
    let root = object("root", "eb", "bl _bridge\n");
    // As many units under other names could be the old ones renamed.
    let extra = object("extra", "ec", "");
    let link = |unit: &PathBuf, extra: Option<&PathBuf>, cold: bool| {
        let mut command = bald_test_support_macho::macho::link_command();
        command
            .args(bald_test_support_incremental::SERIAL_INCREMENTAL)
            .args(bald_test_support_incremental::dylib_args("arm64", "11", "/units"))
            .args([&root, unit])
            .args(extra)
            .args([&pad, &archive]);
        crate::link_edit(&t, &mut command, cold)
    };
    let mut last = unit("unit0", &["shared", "alone"], 0);
    link(&last, None, false);
    for (step, calls, patches) in [
        // `_bridge`'s member still calls `_shared`.
        (1, &["alone"][..], true),
        (2, &["alone", "shared"], true),
        (3, &["alone"], true),
        // Only the unit called `_alone`.
        (4, &[], false),
        // No member that is loaded defines `_other`.
        (5, &["other"], false),
        (6, &["other", "shared"], true),
        (7, &["other"], true),
    ] {
        let next = unit(&format!("unit{step}"), calls, step);
        std::fs::remove_file(&last).unwrap();
        let extra = (step % 2 == 1).then_some(&extra);
        let log = link(&next, extra, false);
        let patches = patches && bald_test_support_incremental::PATCHES_MACHO;
        assert_eq!(log.contains("patch-link:"), patches, "{step}: {log}");
        link(&next, extra, true);
        assert_eq!(defines(&t, "out"), defines(&t, "fresh/out"), "{step}: {log}");
        last = next;
    }
}
