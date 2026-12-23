//! Branches from inside input sections about as long as a branch reaches.
//! The thunks of one lie past its section's end, or before its start.

use bald_test_support_base::elf_tools::{available, tools_available};
use bald_test_support_drivers::CheckedCommand;
use bald_test_support_host_tools::asm_links::AsmLinks;
use bald_test_support_host_tools::clang_targets;
use bald_test_support_lld::{Flavor, reference_lld_path};
use std::process::Command;

const ARM: &str = "armv7-linux-gnueabihf";
const PPC64: &str = "powerpc64le-linux-gnu";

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

/// Conditional branches have short reaches, so a far one brings the thunk
/// groups closer together. Other branches deep inside a large section were
/// then refused, though they reach their target, or a thunk where they need
/// one (a call from code without a TOC pointer).
#[test]
fn a_far_conditional_branch_does_not_shorten_other_branches() {
    let source = ".syntax unified\n.thumb\n.section .text.a,\"ax\"\n.globl f\n.type f,%function\n\
                  f: mov r0, #42\n bx lr\n\
                  .section .text.b,\"ax\"\n.space 0x200000\n.globl _start\n.type _start,%function\n\
                  _start: bl f\n mov r7, #1\n svc #0\n.space 0x200000\n\
                  .section .text.c,\"ax\"\n beq.w f\n bx lr\n";
    exits_with(ARM, "direct", source, &["--no-incremental"], 42);
    let source = ".abiversion 2\n.section .text.a,\"ax\"\n.globl f\n.type f,@function\n\
                  f: addis 2, 12, .TOC.-f@ha\n addi 2, 2, .TOC.-f@l\n.localentry f, .-f\n\
                  addis 3, 2, value@toc@ha\n lwz 3, value@toc@l(3)\n blr\n\
                  .section .text.b,\"ax\"\n.space 0x20000\n.globl _start\n.type _start,@function\n\
                  _start: .localentry _start, 1\n li 2, 0\n bl f@notoc\n li 0, 1\n sc\n.space 0x20000\n\
                  .section .text.c,\"ax\"\n beq f\n blr\n.data\nvalue: .long 42\n";
    exits_with(PPC64, "thunk", source, &["--no-incremental"], 42);
    // The only thunk in reach of this call goes before its section.
    let source = ".abiversion 2\n.section .text.b,\"ax\"\n.space 0x20000\n.globl _start\n.type _start,@function\n\
                  _start: addis 2, 12, .TOC.-_start@ha\n addi 2, 2, .TOC.-_start@l\n.localentry _start, .-_start\n\
                  bl f\n nop\n li 0, 1\n sc\n.space 0x2400000\n\
                  .section .text.c,\"ax\"\n.globl f\n.type f,@function\nf: li 3, 42\n blr\n beq _start\n blr\n";
    exits_with(PPC64, "before", source, &["--no-incremental"], 42);
}

/// An incremental link can give each `.text` section room to grow. After a
/// large section that room put the thunks of its short branches out of reach.
#[test]
fn incremental_slots_keep_the_thunks_of_short_branches_in_reach() {
    for (target, branch, distance) in
        [(ARM, "beq.w f", 1 << 20), (PPC64, "beq f", 1 << 15), ("powerpc-linux-gnu", "beq f", 1 << 15)]
    {
        if !tools_available(&["clang"]) || !clang_targets(&[target]) {
            continue;
        }
        let t = AsmLinks::new();
        let thumb = if target == ARM { ".syntax unified\n.thumb\n.type f,%function\n" } else { "" };
        let (before, after) = (distance * 3, (distance / 10 * 7) & !63);
        let source = format!(
            "{thumb}.section .text.b,\"ax\"\n.globl _start, f\nf: nop\n.space 60\n.section .text.a,\"ax\"\n\
             .space {before}\n_start: {branch}\n nop\n.space {after}\n.section .text.c,\"ax\"\n nop\n"
        );
        let object = t.path(&t.obj_for("short", target, &[], &source));
        for flag in ["--no-incremental", "--incremental"] {
            Command::new(t.bald("ld.bfd")).args([flag, "-o"]).arg(t.path("short")).arg(&object).checked_output();
        }
    }
}

/// LoongArch's `pcaddi` reaches 2 MiB, which that room could use up.
#[test]
fn incremental_slots_keep_loongarch_pcaddi_in_reach() {
    const TARGET: &str = "loongarch64-linux-gnu";
    if !tools_available(&["clang"]) || !clang_targets(&[TARGET]) {
        return;
    }
    let t = AsmLinks::new();
    let source = ".section .text.a,\"ax\"\n.globl _start\n_start: .reloc ., R_LARCH_PCREL20_S2, f\n pcaddi $a0, 0\n\
                  .space 0x160000\n.section .text.b,\"ax\"\nf: nop\n.space 64\n";
    let object = t.path(&t.obj_for("pcaddi", TARGET, &[], source));
    for flag in ["--no-incremental", "--incremental"] {
        Command::new(t.bald("ld.bfd")).args([flag, "-o"]).arg(t.path("pcaddi")).arg(&object).checked_output();
    }
}
