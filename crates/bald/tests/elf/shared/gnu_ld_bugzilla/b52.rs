//! Batch b52: GNU ld PR 22589 (AArch64 PC-relative references to an
//! undefined weak symbol).

use super::*;

/// PR ld/22589: in a static AArch64 program, `adrp x0, w; add x0, x0,
/// :lo12:w` and a PC-relative `.quad w - .` to an undefined weak `w`
/// resolved to the place rather than to 0, so `&w` was not null. An
/// executable at a fixed address can reach 0, so `&w` must read as null.
/// Checks that the program sees null through both forms, in both
/// personalities, statically and as a non-PIE executable.
#[test]
fn pr_22589_aarch64_pc_relative_undefined_weak_is_null_in_a_fixed_executable() {
    if !have(&["aarch64-linux-gnu-as", "qemu-aarch64-static"]) {
        return;
    }
    let t = TestDir::new();
    let object = gas(
        &t,
        "aarch64-linux-gnu-as",
        &[],
        "weak.s",
        ".weak w\n.text\n.globl _start\n_start:\n\
         \tadrp x0, w\n\tadd x0, x0, :lo12:w\n\
         \tadr x2, slot\n\tldr x1, [x2]\n\tadd x1, x1, x2\n\
         \torr x0, x0, x1\n\tcmp x0, #0\n\tcset x0, ne\n\
         \tmov x8, #93\n\tsvc #0\n\
         .data\n.p2align 3\nslot: .quad w - .\n",
    );
    for lld in [false, true] {
        for mode in ["-static", "-no-pie"] {
            let linker = if lld { Command::new(personality_linker(&t, true)) } else { gnu() };
            let exe = t.path(&format!("weak-{lld}{mode}"));
            assert_success(&link_with(linker, &["-m", "aarch64linux", mode], &[&object], &exe));
            let out = qemu_run("qemu-aarch64-static", "/", &exe);
            assert_eq!(out.status.code(), Some(0), "lld={lld} {mode}: &w is not null\n{}", objdump(&["-d"], &exe));
        }
    }
}
