#![cfg(target_os = "linux")]
//! LoongArch64 TLS descriptor addressing at signed addressing limits.
use bald_test_support_host_tools::asm_links::AsmLinks;
use bald_test_support_host_tools::elf_image::Image;

/// What `la.tls.desc $a0, symbol` stands for, which Clang 18 does not know.
fn descriptor(symbol: &str) -> String {
    [
        ("PC_HI20", "pcalau12i $a0, 0"),
        ("PC_LO12", "addi.d $a0, $a0, 0"),
        ("LD", "ld.d $ra, $a0, 0"),
        ("CALL", "jirl $ra, $ra, 0"),
    ]
    .map(|(kind, instruction)| format!(".reloc ., R_LARCH_TLS_DESC_{kind}, {symbol}\n{instruction}\n"))
    .concat()
        + &format!(".type {symbol}, @tls_object\n")
}

#[test]
fn imported_tls_must_reach_the_loader_slot() {
    let Some(t) = AsmLinks::ready(&["clang"], false) else { return };
    let target = "loongarch64-linux-gnu";
    let provider = t.obj_for("provider", target, &[], ".section .tdata,\"awT\",@progbits\n.globl imp\nimp: .word 7\n");
    let source = format!(".text\n.globl _start\n_start:\n{}add.d $a0, $a0, $tp\n", descriptor("imp"));
    let input = t.obj_for("input", target, &[], &source);
    for driver in ["ld.bfd", "ld.lld"] {
        let linker = t.bald(driver);
        t.link_to_ok(&linker, "lib.so", &["-shared", &provider], false);
        // PIE replaces the resolver call with an initial-exec load. A
        // shared library keeps the descriptor and computes its address.
        for (mode, kind, relocation) in
            [("-pie", 11, "R_LARCH_TLS_DESC_LD"), ("-shared", 14, "R_LARCH_TLS_DESC_PC_HI20")]
        {
            let args = [mode, "--no-relax", "-Ttext=0x10000", &input, "lib.so"];
            let link = |got: &str| t.link_to(&linker, "out", &[&args[..], &[got]].concat(), false);
            let near = link("--section-start=.got=0x8000f000");
            assert!(near.status.success(), "{}", String::from_utf8_lossy(&near.stderr));
            let image = Image::read(&t.path("out"));
            let records = image.records(".rela.dyn");
            assert_eq!(records.len(), 1);
            assert_eq!(records[0].kind, kind);
            let words = image.words(".text");
            let low_opcode = if mode == "-pie" { 0x28c0_0084 } else { 0x02c0_0084 };
            let pair = words.windows(2).find(|w| w[0] >> 25 == 0xd && w[1] & 0xffc0_03ff == low_opcode).unwrap();
            let high = (pair[0] << 7) as i32 >> 12;
            let low = (pair[1] << 10) as i32 >> 20;
            let page = image.expect(".text").addr & !0xfff;
            assert_eq!(page.wrapping_add_signed((i64::from(high) << 12) + i64::from(low)), records[0].offset);

            // One page farther, GNU ld 2.44 and LLD 23 silently wrap by 4 GiB.
            let far = link("--section-start=.got=0x80010000");
            let stderr = String::from_utf8_lossy(&far.stderr);
            assert!(!far.status.success(), "{driver} {mode} accepted an unreachable slot");
            assert!(stderr.contains(relocation) && stderr.contains("out of range"), "{stderr}");
        }
    }
}

#[test]
fn local_tls_offset_must_survive_word_sign_extension() {
    let Some(t) = AsmLinks::ready(&["clang"], false) else { return };
    // NOBITS puts the symbol at the limit without a large file.
    for gap in [0x7fff_ffff_u32, 0x8000_0000] {
        let source = format!(
            ".text\n.globl _start\n_start:\n{}add.d $a0, $a0, $tp\n\
             .section .tbss,\"awT\",@nobits\n.space {gap}\nown: .space 1\n",
            descriptor("own")
        );
        let input = t.obj_for("local", "loongarch64-linux-gnu", &[], &source);
        for driver in ["ld.bfd", "ld.lld"] {
            let out = t.link_to(&t.bald(driver), "out", &["-pie", "--no-relax", &input], false);
            let stderr = String::from_utf8_lossy(&out.stderr);
            if gap == 0x8000_0000 {
                assert!(!out.status.success(), "{driver} truncated the TP offset");
                assert!(stderr.contains("R_LARCH_TLS_DESC_LD") && stderr.contains("out of range"), "{stderr}");
            } else {
                assert!(out.status.success(), "{stderr}");
                let image = Image::read(&t.path("out"));
                assert!(image.records(".rela.dyn").is_empty());
                // lu12i.w $a0, -524288 followed by addi.w $a0, $a0, -1.
                assert!(image.words(".text").windows(2).any(|w| w == [0x1500_0004, 0x02bf_fc84]));
            }
        }
    }
}
