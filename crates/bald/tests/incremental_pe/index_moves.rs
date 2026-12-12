//! llvm-lib's archive map names each symbol's last definer. A changed
//! member that gains a copy of an inline function a member before it holds
//! takes that name's entry, and the unchanged member's index changes too.
use crate::support::{exported_f_value, link_exported_f};
use bald_test_support_pe::pe::{P, assert_ok, has, stderr, tools};
use std::path::Path;
use std::process::Output;

const TARGET: &str = "x86_64-pc-windows-msvc";

fn link(t: &P, inputs: &[&Path], fresh: bool) -> Output {
    let directory = t.path(if fresh { "fresh" } else { "live" });
    std::fs::create_dir_all(&directory).unwrap();
    link_exported_f(t, inputs, &directory.join("app.exe"), fresh, &[])
}

fn function(name: &str, body: &str, any: bool) -> String {
    let section = if any { format!(".section .text${name},\"xr\",discard,{name}\n") } else { ".text\n".into() };
    format!("{section}.globl {name}\n{name}: {body}\n")
}

/// Moving the entry of a copy nothing refers to undefined patches; one
/// another object calls could fetch a different member, and the patch
/// selects the archive's members again.
#[test]
fn index_entries_of_unreferenced_copies_move_between_linked_members() {
    bald_test_support_host_tools::skip_unless!(tools() && has("llvm-lib"));
    for referenced in [false, true] {
        let t = P::new();
        let calls = if referenced { "call f; call h; call dup; ret" } else { "call f; call h; ret" };
        let entry = t.cc_flags(TARGET, "entry.s", &function("entry", calls, false), &[]);
        let dup = function("dup", "mov $7,%eax; ret", true);
        let b = t.cc_flags(TARGET, "b.s", &(function("h", "jmp dup", false) + &dup), &[]);
        let a = |value: u32, copy: bool| {
            let source = function("f", &format!("mov ${value},%eax; ret"), false);
            let source = if copy { source + &function("g", "jmp dup", false) + &dup } else { source };
            let a = t.cc_flags(TARGET, "a.s", &source, &[]);
            let _ = std::fs::remove_file(t.path("lib.lib"));
            t.llvm_lib("lib.lib", &[&b, &a])
        };
        let lib = a(1, false);
        let inputs = [&entry as &Path, &lib];
        assert_ok(&link(&t, &inputs, false));
        a(2, true);
        let output = link(&t, &inputs, false);
        assert_ok(&output);
        let log = stderr(&output);
        assert_eq!(log.contains("may now select different members"), referenced, "{log}");
        if !referenced {
            assert!(log.contains("pe-replace:"), "{log}");
        }
        assert_ok(&link(&t, &inputs, true));
        assert_eq!(exported_f_value(&t.path("live/app.exe")), 2);
        assert_eq!(exported_f_value(&t.path("fresh/app.exe")), 2);
    }
}
