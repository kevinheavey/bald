#![cfg(target_os = "linux")]

use bald_test_support_base::elf_tools::{bald_ok, clang_object, read_at_va, tools_available};

#[test]
fn cortex_a8_preserves_a_weak_call_relaxed_to_nop() {
    if !tools_available(&["clang"]) {
        return;
    }
    let dir = tempfile::tempdir().unwrap();
    // On the first page the undefined weak symbol's zero value looks
    // like an in-page target. Relocation replaces the BL with NOP.W.
    let obj = clang_object(
        &dir.path().join("weak.s"),
        ".syntax unified\n.arch armv7-a\n.thumb\n.text\n.weak missing\n.org 0xffa\n\
         .global _start\n.thumb_func\n_start:\nmov.w r0,#42\nbl missing\nmovs r7,#1\nsvc #0\n",
        &["-target", "armv7-linux-gnueabihf"],
    );
    for flavor in ["ld.bfd", "ld.lld"] {
        for fix in [false, true] {
            let mut args = vec!["-flavor", flavor, "-m", "armelf_linux_eabi", "-Ttext=0"];
            if fix {
                args.push("--fix-cortex-a8");
            } else if flavor == "ld.bfd" {
                args.push("--no-fix-cortex-a8");
            }
            let out = dir.path().join("out");
            bald_ok(&out, &args, &[&obj]);
            assert_eq!(read_at_va(&out, 0xffe, 4), [0xaf, 0xf3, 0, 0x80], "{args:?}");
        }
    }
}
