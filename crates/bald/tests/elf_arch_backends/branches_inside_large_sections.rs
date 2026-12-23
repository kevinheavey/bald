//! Branches from inside input sections about as long as a branch reaches.
//! The thunks of one lie past its section's end, or before its start.

use bald_test_support_base::elf_tools::{available, tools_available};
use bald_test_support_drivers::CheckedCommand;
use bald_test_support_host_tools::asm_links::AsmLinks;
use bald_test_support_host_tools::clang_targets;
use bald_test_support_lld::{Flavor, reference_lld_path};
use std::process::Command;

const ARM: &str = "armv7-linux-gnueabihf";

/// Link `source` as LLD 23 and with bald under both names, and expect the
/// images to exit with `code`.
fn exits_with(target: &str, name: &str, source: &str, flags: &[&str], code: i32) {
    if !tools_available(&["clang"]) || !clang_targets(&[target]) {
        return;
    }
    let t = AsmLinks::new();
    let object = t.path(&t.obj_for("large", target, &[], source));
    let reference = reference_lld_path(Flavor::LdLld);
    let bald = [t.bald("ld.bfd"), t.bald("ld.lld")];
    for linker in reference.exists().then_some(reference).iter().chain(&bald) {
        let output = t.path("large");
        let flags = if bald.contains(linker) { flags } else { &[] };
        Command::new(linker).args(flags).arg(&object).arg("-o").arg(&output).checked_output();
        // Thunks for code without a TOC pointer may use POWER10's prefixes.
        let (qemu, cpu) = if target == ARM { ("qemu-arm-static", "max") } else { ("qemu-ppc64le-static", "power10") };
        if available(qemu) {
            let status = Command::new(qemu).args(["-cpu", cpu]).arg(&output).status().unwrap();
            assert_eq!(status.code(), Some(code), "{name} {}: {status:?}", linker.display());
        }
    }
}

/// `beq.w` reaches 1 MiB, and half of it was kept for the thunks: with the
/// end of its section further away than that, the link failed.
#[test]
fn a_branch_uses_a_thunk_at_the_far_end_of_its_reach() {
    for (before, after) in [(0x20_0000, 0xc_0000), (0xc_0000, 0x20_0000), (0x20_0000, 0xf_fe00)] {
        let source = format!(
            ".syntax unified\n.thumb\n.section .text.a,\"ax\"\n.globl far\n.type far,%function\n\
             far: mov r0, #42\n mov r7, #1\n svc #0\n.space 0x200000\n\
             .section .text.b,\"ax\"\n.space {before}\n.globl _start\n.type _start,%function\n\
             _start: cmp r0, r0\n beq.w far\n udf #0\n.space {after}\n.section .text.c,\"ax\"\n nop\n"
        );
        exits_with(ARM, &format!("{before:#x} {after:#x}"), &source, &["--no-incremental"], 42);
    }
}
