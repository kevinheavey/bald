use crate::support::link;
use bald_test_support_base::elf_core::TestDir;
use bald_test_support_base::elf_tools::{available, clang_object, read_at_va, sym_addr};
use std::process::Command;

#[test]
fn initial_exec_loads_preserve_register_data_flow() {
    for (target, qemu) in
        [("aarch64-linux-gnu", "qemu-aarch64-static"), ("aarch64_be-linux-gnu", "qemu-aarch64_be-static")]
    {
        if !available("clang") || !available(qemu) {
            eprintln!("skipping: clang or {qemu} unavailable");
            continue;
        }
        let t = TestDir::new();
        for padding in [0, 0x10000] {
            for (base, dest) in [("x0", "x0"), ("x1", "x0"), ("x20", "x21")] {
                for gap in ["", "nop\n"] {
                    let preserve_base = if base != dest {
                        format!("adrp x5,_GLOBAL_OFFSET_TABLE_\ncmp {base},x5\nb.ne bad\n")
                    } else {
                        String::new()
                    };
                    let object = clang_object(
                        &t.path("input.s"),
                        &format!(
                            ".text\n.globl _start\n_start:\nmov {dest},#0x20000\n\
                             adrp {base},:gottprel:v\n{gap}ldr {dest},[{base},:gottprel_lo12:v]\n\
                             {preserve_base}mov x3,#16\nmovk x3,#{},lsl #16\ncmp {dest},x3\n\
                             mov x0,#37\nmov x1,#99\ncsel x0,x0,x1,eq\nb exit\nbad:mov x0,#99\nexit:mov x8,#93\nsvc #0\n\
                             .section .tdata,\"awT\",@progbits\n.p2align 3\n.space {padding}\nv:.quad 37\n\
                             .section .note.GNU-stack,\"\",@progbits\n",
                            padding >> 16
                        ),
                        &["-target", target],
                    );
                    for mode in ["ld.bfd", "ld.lld"] {
                        for partial in [false, true] {
                            let combined = t.path("combined.o");
                            let input = if partial {
                                let out = link(&object, &combined, &["-flavor", mode, "-r"]);
                                assert!(out.status.success(), "{out:?}");
                                &combined
                            } else {
                                &object
                            };
                            let image = t.path("image");
                            let out = link(input, &image, &["-flavor", mode, "-static"]);
                            assert!(out.status.success(), "{out:?}");
                            let out = Command::new(qemu).arg(image).output().unwrap();
                            assert_eq!(
                                out.status.code(),
                                Some(37),
                                "{target} {mode} {base}/{dest} padding={padding} gap={gap:?} partial={partial}: {out:?}"
                            );
                        }
                    }
                }
            }
        }
    }
}

/// Tail-merging can share one `ldr xN, [xN, :gottprel_lo12:v]` between a
/// non-adjacent `adrp xN, :gottprel:v; b shared` and a fall-through `adrp`.
/// Rewriting the shared `ldr` to `movk` leaves the non-adjacent `adrp`'s GOT
/// page in the upper bits of `xN` and crashes when that branch is taken.
#[test]
fn initial_exec_tail_merged_load_does_not_rewrite_to_movk() {
    if !available("clang") {
        eprintln!("skipping: clang unavailable");
        return;
    }
    let t = TestDir::new();
    for padding in [0usize, 0x10000] {
        let object = clang_object(
            &t.path("diamond.s"),
            &format!(
                ".text\n\
                 .globl load_tls\n\
                 load_tls:\n\
                 cbnz x0, 1f\n\
                 adrp x8, :gottprel:v\n\
                 b shared_ldr\n\
                 1:\n\
                 adrp x8, :gottprel:v\n\
                 .globl shared_ldr\n\
                 shared_ldr:\n\
                 ldr x8, [x8, :gottprel_lo12:v]\n\
                 mov x0, x8\n\
                 ret\n\
                 .globl _start\n\
                 _start:\n\
                 mov x0, #0\n\
                 bl load_tls\n\
                 mov x19, x0\n\
                 mov x0, #1\n\
                 bl load_tls\n\
                 mov x3, #16\n\
                 movk x3, #{}, lsl #16\n\
                 cmp x19, x3\n\
                 b.ne bad\n\
                 cmp x0, x3\n\
                 b.ne bad\n\
                 mov x0, #37\n\
                 b exit\n\
                 bad:\n\
                 mov x0, #99\n\
                 exit:\n\
                 mov x8, #93\n\
                 svc #0\n\
                 .section .tdata,\"awT\",@progbits\n\
                 .p2align 3\n\
                 .space {padding}\n\
                 v: .quad 42\n\
                 .section .note.GNU-stack,\"\",@progbits\n",
                padding >> 16
            ),
            &["-target", "aarch64-linux-gnu"],
        );
        for mode in ["ld.bfd", "ld.lld"] {
            let image = t.path("diamond");
            let out = link(&object, &image, &["-flavor", mode, "-static"]);
            assert!(out.status.success(), "{mode} padding={padding}: {out:?}");
            let shared = u32::from_le_bytes(read_at_va(&image, sym_addr(&image, "shared_ldr"), 4).try_into().unwrap());
            // Must never be MOVK (0xf280_0000 mask 0xff80_0000), which depends
            // on the upper bits of x8 having been cleared by a paired MOVZ.
            assert_ne!(
                shared & 0xff80_0000,
                0xf280_0000,
                "{mode} padding={padding:#x}: shared_ldr rewritten to movk ({shared:#010x})"
            );
            if padding == 0 {
                // Small offset: MOVZ x8, #16 initializes x8 without reading it.
                assert_eq!(shared, 0xd280_0208, "{mode}: expected movz x8, #16, got {shared:#010x}");
            } else {
                // Large offset: keeps the 64-bit unsigned-offset LDR from the GOT slot.
                assert_eq!(
                    shared & 0xffc0_03ff,
                    0xf940_0108,
                    "{mode}: expected ldr x8, [x8, #...], got {shared:#010x}"
                );
            }
            if cfg!(all(target_arch = "aarch64", target_os = "linux")) {
                let run = Command::new(&image).output().unwrap();
                assert_eq!(run.status.code(), Some(37), "{mode} padding={padding:#x}: {run:?}");
            } else if available("qemu-aarch64-static") {
                let run = Command::new("qemu-aarch64-static").arg(&image).output().unwrap();
                assert_eq!(run.status.code(), Some(37), "{mode} padding={padding:#x}: {run:?}");
            }
        }
    }
}
