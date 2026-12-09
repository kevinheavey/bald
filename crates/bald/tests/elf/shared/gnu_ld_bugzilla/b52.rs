//! Batch b52: GNU ld PRs 22589 (AArch64 PC-relative references to an
//! undefined weak symbol) and 29284 (an empty input file read as a script).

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

/// PR ld/29284: an empty file named like an object (a truncated `.o` from
/// an interrupted build) was silently read as an empty linker script.
/// Checks that the link still succeeds but warns for `.o`, `.obj`, `.a`,
/// `.so` and `.so.N` names, and stays quiet for other names, in both
/// personalities.
#[test]
fn pr_29284_empty_object_named_input_draws_a_warning() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let object = gas(&t, "as", &[], "start.s", ".text\n.globl _start\n_start: ret\n");
    for name in ["empty.o", "empty.obj", "libempty.a", "libempty.so", "libempty.so.1.2", "empty.ld", "empty"] {
        std::fs::write(t.path(name), b"").unwrap();
        let warns = !name.ends_with(".ld") && name != "empty";
        for lld in [false, true] {
            let linker = if lld { Command::new(personality_linker(&t, true)) } else { gnu() };
            let out = link_with(linker, &[], &[&object, &t.path(name)], &t.path("out"));
            assert_success(&out);
            let stderr = String::from_utf8_lossy(&out.stderr);
            assert_eq!(
                stderr.contains("empty file treated as an empty linker script"),
                warns,
                "lld={lld} {name}: {stderr}"
            );
            if warns {
                assert!(stderr.contains(name), "lld={lld}: {stderr}");
            }
        }
    }
}
