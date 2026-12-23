//! Selector stubs (`_objc_msgSend$name`) the linker makes for a patch.
use bald_test_support_base::bald_executable;
use bald_test_support_host_tools::skip_unless;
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
                assert!(log.contains("patch-link:"), "{arch}, {length}: {log}");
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
