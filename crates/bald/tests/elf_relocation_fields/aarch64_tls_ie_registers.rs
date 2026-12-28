use crate::support::link;
use bald_elf64_view::Elf64View;
use bald_test_support_base::elf_core::TestDir;
use bald_test_support_base::elf_tools::{available, clang_object};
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

/// Build an AArch64 ELF64 relocatable object containing a tail-merged TLS IE
/// diamond (`cbnz -> adrp; b shared_ldr` / `adrp` falling through to
/// `shared_ldr: ldr x8, [x8, :gottprel_lo12:v]`) plus `_start` calling both
/// paths. Built directly in Rust so the test runs without `clang` or `readelf`.
fn tail_merged_tls_ie_object(padding: usize) -> Vec<u8> {
    const SHF_WRITE: u64 = 0x1;
    const SHF_ALLOC: u64 = 0x2;
    const SHF_EXECINSTR: u64 = 0x4;
    const SHF_TLS: u64 = 0x400;
    const R_AARCH64_TLSIE_ADR_GOTTPREL_PAGE21: u64 = 541;
    const R_AARCH64_TLSIE_LD64_GOTTPREL_LO12_NC: u64 = 542;

    let text_words: [u32; 23] = [
        // load_tls (0x00):
        0xb500_0060, // cbnz x0, +0x0c
        0x9000_0008, // adrp x8, :gottprel:v
        0x1400_0002, // b shared_ldr (+0x08 -> 0x10)
        0x9000_0008, // adrp x8, :gottprel:v
        // shared_ldr (0x10):
        0xf940_0108, // ldr x8, [x8, :gottprel_lo12:v]
        0xaa08_03e0, // mov x0, x8
        0xd65f_03c0, // ret
        // _start (0x1c):
        0xd280_0000,                                   // mov x0, #0
        0x97ff_fff8,                                   // bl load_tls (-0x20)
        0xaa00_03f3,                                   // mov x19, x0
        0xd280_0020,                                   // mov x0, #1
        0x97ff_fff5,                                   // bl load_tls (-0x2c)
        0xd280_0203,                                   // mov x3, #16
        0xf2a0_0003 | (((padding >> 16) as u32) << 5), // movk x3, #(padding >> 16), lsl #16
        0xeb03_027f,                                   // cmp x19, x3
        0x5400_00a1,                                   // b.ne bad (0x50)
        0xeb03_001f,                                   // cmp x0, x3
        0x5400_0061,                                   // b.ne bad (0x50)
        0xd280_04a0,                                   // mov x0, #37
        0x1400_0002,                                   // b exit (0x54)
        // bad (0x50):
        0xd280_0c60, // mov x0, #99
        // exit (0x54):
        0xd280_0ba8, // mov x8, #93
        0xd400_0001, // svc #0
    ];
    let text: Vec<u8> = text_words.into_iter().flat_map(u32::to_le_bytes).collect();
    let mut tdata = vec![0u8; padding + 8];
    tdata[padding..].copy_from_slice(&42u64.to_le_bytes());

    let mut rela = Vec::new();
    for (offset, rtype) in [
        (0x04u64, R_AARCH64_TLSIE_ADR_GOTTPREL_PAGE21),
        (0x0cu64, R_AARCH64_TLSIE_ADR_GOTTPREL_PAGE21),
        (0x10u64, R_AARCH64_TLSIE_LD64_GOTTPREL_LO12_NC),
    ] {
        rela.extend_from_slice(&offset.to_le_bytes());
        // Symbol index 1 is `v`.
        rela.extend_from_slice(&((1u64 << 32) | rtype).to_le_bytes());
        rela.extend_from_slice(&0i64.to_le_bytes());
    }

    let strtab = b"\0v\0_start\0";
    let shstrtab = b"\0.text\0.tdata\0.rela.text\0.symtab\0.strtab\0.shstrtab\0.note.GNU-stack\0";

    let mut symtab = vec![0u8; 24]; // null symbol
    let push_sym = |buf: &mut Vec<u8>, name: u32, info: u8, shndx: u16, value: u64, size: u64| {
        buf.extend_from_slice(&name.to_le_bytes());
        buf.push(info);
        buf.push(0);
        buf.extend_from_slice(&shndx.to_le_bytes());
        buf.extend_from_slice(&value.to_le_bytes());
        buf.extend_from_slice(&size.to_le_bytes());
    };
    // 1: local STT_TLS `v` in .tdata (shndx 2)
    push_sym(&mut symtab, 1, 6, 2, padding as u64, 8);
    // 2: global STT_FUNC `_start` in .text (shndx 1)
    push_sym(&mut symtab, 3, (1 << 4) | 2, 1, 0x1c, 0);

    let mut elf = vec![0u8; 64];
    let append = |buf: &mut Vec<u8>, data: &[u8], align: usize| -> u64 {
        while !buf.len().is_multiple_of(align) {
            buf.push(0);
        }
        let off = buf.len() as u64;
        buf.extend_from_slice(data);
        off
    };
    let text_off = append(&mut elf, &text, 4);
    let tdata_off = append(&mut elf, &tdata, 8);
    let rela_off = append(&mut elf, &rela, 8);
    let symtab_off = append(&mut elf, &symtab, 8);
    let strtab_off = append(&mut elf, strtab, 1);
    let shstrtab_off = append(&mut elf, shstrtab, 1);
    while !elf.len().is_multiple_of(8) {
        elf.push(0);
    }
    let shoff = elf.len() as u64;

    // ELF64 little-endian ET_REL EM_AARCH64 (183) header.
    elf[0..16].copy_from_slice(&[0x7f, b'E', b'L', b'F', 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]);
    elf[16..18].copy_from_slice(&1u16.to_le_bytes()); // ET_REL
    elf[18..20].copy_from_slice(&183u16.to_le_bytes()); // EM_AARCH64
    elf[20..24].copy_from_slice(&1u32.to_le_bytes()); // EV_CURRENT
    elf[40..48].copy_from_slice(&shoff.to_le_bytes());
    elf[52..54].copy_from_slice(&64u16.to_le_bytes()); // e_ehsize
    elf[58..60].copy_from_slice(&64u16.to_le_bytes()); // e_shentsize
    elf[60..62].copy_from_slice(&8u16.to_le_bytes()); // e_shnum
    elf[62..64].copy_from_slice(&6u16.to_le_bytes()); // e_shstrndx (.shstrtab)

    let push_shdr = |buf: &mut Vec<u8>,
                     name: u32,
                     stype: u32,
                     flags: u64,
                     off: u64,
                     size: u64,
                     link: u32,
                     info: u32,
                     align: u64,
                     entsize: u64| {
        buf.extend_from_slice(&name.to_le_bytes());
        buf.extend_from_slice(&stype.to_le_bytes());
        buf.extend_from_slice(&flags.to_le_bytes());
        buf.extend_from_slice(&0u64.to_le_bytes()); // sh_addr
        buf.extend_from_slice(&off.to_le_bytes());
        buf.extend_from_slice(&size.to_le_bytes());
        buf.extend_from_slice(&link.to_le_bytes());
        buf.extend_from_slice(&info.to_le_bytes());
        buf.extend_from_slice(&align.to_le_bytes());
        buf.extend_from_slice(&entsize.to_le_bytes());
    };
    push_shdr(&mut elf, 0, 0, 0, 0, 0, 0, 0, 0, 0); // 0: null
    push_shdr(&mut elf, 1, 1, SHF_ALLOC | SHF_EXECINSTR, text_off, text.len() as u64, 0, 0, 4, 0); // 1: .text
    push_shdr(&mut elf, 7, 1, SHF_ALLOC | SHF_WRITE | SHF_TLS, tdata_off, tdata.len() as u64, 0, 0, 8, 0); // 2: .tdata
    push_shdr(&mut elf, 14, 4, 0, rela_off, rela.len() as u64, 4, 1, 8, 24); // 3: .rela.text
    push_shdr(&mut elf, 25, 2, 0, symtab_off, symtab.len() as u64, 5, 2, 8, 24); // 4: .symtab
    push_shdr(&mut elf, 33, 3, 0, strtab_off, strtab.len() as u64, 0, 0, 1, 0); // 5: .strtab
    push_shdr(&mut elf, 41, 3, 0, shstrtab_off, shstrtab.len() as u64, 0, 0, 1, 0); // 6: .shstrtab
    push_shdr(&mut elf, 51, 1, 0, 0, 0, 0, 0, 1, 0); // 7: .note.GNU-stack
    elf
}

/// Tail-merging can share one `ldr xN, [xN, :gottprel_lo12:v]` between a
/// non-adjacent `adrp xN, :gottprel:v; b shared` and a fall-through `adrp`.
/// Rewriting the shared `ldr` to `movk` leaves the non-adjacent `adrp`'s GOT
/// page in the upper bits of `xN` and crashes when that branch is taken.
#[test]
fn initial_exec_tail_merged_load_does_not_rewrite_to_movk() {
    let t = TestDir::new();
    for padding in [0usize, 0x10000] {
        let object = t.write(&format!("diamond_{padding}.o"), tail_merged_tls_ie_object(padding));
        for mode in ["ld.bfd", "ld.lld"] {
            let image = t.path(&format!("diamond_{mode}_{padding}"));
            let out = link(&object, &image, &["-flavor", mode, "-static"]);
            assert!(out.status.success(), "{mode} padding={padding}: {out:?}");
            let bytes = std::fs::read(&image).unwrap();
            let view = Elf64View::parse(&bytes).unwrap();
            let text_section = view.sections().find(|section| view.section_name_eq(*section, b".text")).unwrap();
            let text = &bytes[text_section.file_range(bytes.len()).unwrap()];
            // Sanity-check that `.text` starts at `load_tls` (`cbnz x0, +0x0c`),
            // so `shared_ldr` sits at offset 0x10.
            assert_eq!(u32::from_le_bytes(text[0..4].try_into().unwrap()), 0xb500_0060);
            let shared = u32::from_le_bytes(text[0x10..0x14].try_into().unwrap());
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
