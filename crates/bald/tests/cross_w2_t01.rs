#![cfg(target_os = "linux")]

use bald_test_support_host_tools::asm_links::AsmLinks;

#[test]
fn arm_static_base_follows_the_defining_section_at_segment_end() {
    let Some(t) = AsmLinks::ready(&["clang", "llvm-objcopy"], false) else { return };
    let target = "armv7a-linux-gnueabi";
    t.obj_for(
        "ref",
        target,
        &[],
        ".syntax unified\n.arm\n.globl _start, limit\n_start:\n\
         .reloc ., R_ARM_MOVW_BREL_NC, limit\nmovw r0, #65532\n\
         .reloc ., R_ARM_MOVT_BREL, limit\nmovt r0, #65532\n\
         .reloc ., R_ARM_SBREL32, limit\n.word -4\n",
    );
    t.obj_for("data", target, &[], ".section .first,\"aw\"\n.space 12\n.data\n.globl limit\n.word 37\nlimit:\n");
    // limit - 4 is the last word in the writable segment. Move its offset across a MOVT carry.
    for flavor in ["ld.bfd", "ld.lld"] {
        let ld = t.bald(flavor);
        t.link_to_ok(&ld, "partial.o", &["-r", "ref.o", "data.o"], false);
        for (base, offset) in [(0x20004, 0xfffc_u32), (0x20000, 0x10000)] {
            t.write(
                "layout.ld",
                &format!(
                    "PHDRS {{ code PT_LOAD FLAGS(5); rw PT_LOAD FLAGS(6); }}\n\
                     SECTIONS {{ .text 0x10000 : {{ *(.text) }} :code\n\
                     .first {base:#x} : {{ *(.first) }} :rw .data 0x30000 : {{ *(.data) }} :rw }}\n"
                ),
            );
            for inputs in [&["ref.o", "data.o"][..], &["partial.o"]] {
                let mut args = vec!["-static", "-T", "layout.ld"];
                args.extend_from_slice(inputs);
                t.link_to_ok(&ld, "out", &args, false);
                let text = t.dump(".text");
                let imm = |i: usize| {
                    let insn = u32::from_le_bytes(text[i..i + 4].try_into().unwrap());
                    (insn & 0xfff) | ((insn >> 4) & 0xf000)
                };
                assert_eq!(imm(0) | (imm(4) << 16), offset, "{flavor} {inputs:?}");
                assert_eq!(text[8..12], offset.to_le_bytes(), "{flavor} {inputs:?}");
            }
        }
    }
}
