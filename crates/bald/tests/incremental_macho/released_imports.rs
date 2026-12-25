//! Relinks that drop the last use of an import.
#![cfg(unix)]

use bald_test_support_drivers::CheckedCommand;
use bald_test_support_macho::image::{chained_imports, symbol_table};
use bald_test_support_macho::macho::{Md, link_command, objdump};
use std::collections::BTreeSet;

struct Build {
    t: Md,
    arch: &'static str,
    flags: [&'static str; 2],
}

/// What an image asks of its libraries: its undefined symbols, and the
/// names dyld looks up.
type Asked = (BTreeSet<String>, BTreeSet<String>);

impl Build {
    fn compile(&self, name: &str, body: &str) {
        let source = format!("{body}\n.subsections_via_symbols\n");
        self.t.cc_for(&format!("{}-apple-macos14", self.arch), &format!("{name}.s"), &source);
    }

    /// The edited object: what it calls, and what its data points at.
    fn edit(&self, calls: &[&str], pointers: &[&str], value: u32) {
        let (call, set, back) = if self.arch == "arm64" {
            ("bl", format!("mov w0, #{value}"), "ret")
        } else {
            ("callq", format!("movl ${value}, %eax"), "retq")
        };
        let calls: String = calls.iter().map(|name| format!("{call} _{name}\n")).collect();
        let pointers: String = pointers.iter().map(|name| format!(".quad _{name}\n")).collect();
        self.compile(
            "edit",
            &format!(".text\n.globl _start\n.p2align 2\n_start:\n{calls}{set}\n{back}\n.data\n.globl _table\n.p2align 3\n_table: .quad 0\n{pointers}"),
        );
    }

    fn link(&self, fresh: bool) -> String {
        let mut command = link_command();
        command
            .args(["--threads=1", "--incremental", "--stats", "--no-fork"])
            .args(bald_test_support_incremental::dylib_args(self.arch, "14", "/program"))
            .args(self.flags.iter().filter(|flag| !flag.is_empty()))
            .args(["edit.o", "keep.o", "libl.dylib"].map(|name| self.t.path(name)));
        crate::link_edit(&self.t, &mut command, fresh)
    }

    fn asked(&self, name: &str) -> Asked {
        let path = self.t.path(name);
        let image = std::fs::read(&path).unwrap();
        let undefined = symbol_table(&image).into_iter().filter(|symbol| symbol.n_type & 0xf == 1).map(|s| s.name);
        let bound = if self.flags[0] == "-fixup_chains" {
            chained_imports(&image).into_iter().map(|(name, _)| name).collect()
        } else {
            (["--bind", "--lazy-bind"].iter())
                .flat_map(|table| {
                    let text = objdump(&["--macho", table], &path);
                    (text.lines().filter(|line| line.contains(" 0x")))
                        .filter_map(|line| line.split_whitespace().last().map(str::to_owned))
                        .collect::<Vec<_>>()
                })
                .collect()
        };
        (undefined.collect(), bound)
    }

    /// Relink, and compare what the image asks for with a fresh link's.
    fn relink(&self, what: &str) -> String {
        let log = self.link(false);
        self.link(true);
        let (now, fresh) = (self.asked("out"), self.asked("fresh/out"));
        assert_eq!(now, fresh, "{} {:?} {what}: {log}", self.arch, self.flags);
        assert!(!fresh.1.is_empty(), "{} {:?} {what}: nothing is bound", self.arch, self.flags);
        log
    }
}

/// dyld looks up every name an image asks for, and stops the program at one
/// that is missing. So a patch that drops the last use of an import must
/// stop asking for it, and must ask again when a use comes back.
#[test]
fn a_patch_stops_asking_for_an_import_that_lost_its_last_use() {
    for arch in ["arm64", "x86_64"] {
        for fixups in ["-fixup_chains", "-no_fixup_chains"] {
            for strip in ["", "-dead_strip"] {
                let Some(t) = Md::with_tools() else { return };
                std::fs::create_dir(t.path("fresh")).unwrap();
                let build = Build { t, arch, flags: [fixups, strip] };
                build.compile("lib", ".text\n.globl _f, _g, _h, _i\n_f: nop\n_g: nop\n_h: nop\n_i: nop");
                (link_command().args(bald_test_support_incremental::dylib_args(arch, "14", "/libl.dylib")))
                    .arg(build.t.path("lib.o"))
                    .arg("-o")
                    .arg(build.t.path("libl.dylib"))
                    .checked_output();
                let call = if arch == "arm64" { "b" } else { "jmp" };
                let keep = |name: &str| {
                    build.compile(
                        "keep",
                        &format!(".text\n.globl _keep\n.p2align 2\n_keep: {call} _{name}\n.space 65536"),
                    );
                };
                keep("f");
                build.edit(&["g", "h"], &["h", "i"], 1);
                build.relink("the first link");
                for (what, calls, pointers) in [
                    ("a call goes", &["h"][..], &["h", "i"][..]),
                    ("a pointer goes", &["h"], &["h"]),
                    ("only the body changes", &["h"], &["h"]),
                    ("the call comes back", &["h", "g"], &["h"]),
                    ("a call and its pointer go", &["g"], &[]),
                    ("all go", &[], &[]),
                    ("a pointer comes back", &[], &["g"]),
                    ("all come back", &["g", "h", "i"], &["i", "h"]),
                    ("all go again", &[], &[]),
                ] {
                    build.edit(calls, pointers, what.len() as u32);
                    let log = build.relink(what);
                    assert!(log.contains("patch-link:"), "{arch} {fixups} {strip} {what}: {log}");
                }
                // The library's last import: a fresh link may treat the
                // library itself differently then.
                build.edit(&["g"], &[], 90);
                build.relink("one import more");
                build.compile("keep", ".text\n.globl _keep\n.p2align 2\n_keep: nop\n.space 65536");
                build.edit(&[], &[], 91);
                build.link(false);
                build.edit(&[], &[], 92);
                let _ = std::fs::remove_file(build.t.path("fresh/out"));
                build.link(true);
                build.link(false);
                assert_eq!(build.asked("out"), build.asked("fresh/out"), "{arch} {fixups} {strip} the last import");
            }
        }
    }
}

/// An edit that drops the only landing pad of a program drops two imports:
/// the one its code calls and the personality routine, which only the unwind
/// table names. A patch that takes out the first must not leave the second.
#[test]
fn dropping_the_last_landing_pad_leaves_no_personality_routine() {
    let Some(t) = Md::with_tools() else { return };
    std::fs::create_dir(t.path("fresh")).unwrap();
    let build = Build { t, arch: "arm64", flags: ["-fixup_chains", "-dead_strip"] };
    build.compile("lib", ".text\n.globl _f, ___gxx_personality_v0, __Unwind_Resume\n_f: nop\n___gxx_personality_v0: nop\n__Unwind_Resume: nop");
    (link_command().args(bald_test_support_incremental::dylib_args("arm64", "14", "/libl.dylib")))
        .arg(build.t.path("lib.o"))
        .arg("-o")
        .arg(build.t.path("libl.dylib"))
        .checked_output();
    build.compile("keep", ".text\n.globl _keep\n.p2align 2\n_keep: b _f\n.space 65536");
    let edit = |pad: bool, value: u32| {
        let (begin, call, end) = if pad {
            (
                ".cfi_personality 155, ___gxx_personality_v0\n.cfi_lsda 16, l_table\n",
                "bl __Unwind_Resume\n",
                ".section __TEXT,__gcc_except_tab\n.p2align 2\nl_table: .long 0x00ff00ff\n",
            )
        } else {
            ("", "", "")
        };
        build.compile(
            "edit",
            &format!(
                ".text\n.globl _start\n.p2align 2\n_start:\n.cfi_startproc\n{begin}stp x29, x30, [sp, #-16]!\nmov x29, sp\n\
                 .cfi_def_cfa w29, 16\n.cfi_offset w30, -8\n.cfi_offset w29, -16\n{call}mov w0, #{value}\n\
                 ldp x29, x30, [sp], #16\nret\n.cfi_endproc\n{end}"
            ),
        );
    };
    edit(true, 1);
    build.relink("the first link");
    assert!(build.asked("out").0.contains("___gxx_personality_v0"));
    edit(true, 2);
    let log = build.relink("only the body changes");
    assert!(log.contains("patch-link:"), "{log}");
    edit(false, 3);
    build.relink("the landing pad goes");
    edit(true, 4);
    build.relink("the landing pad comes back");
}
