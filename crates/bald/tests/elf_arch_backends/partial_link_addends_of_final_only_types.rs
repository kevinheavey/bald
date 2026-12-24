#![cfg(target_os = "linux")]
//! A `-r` link moves the addend of every relocation against a section symbol
//! whose field is known, including those of types only another linker's final
//! link carries out, as GNU ld 2.44 does.

use bald_test_support_host_tools::asm_links::AsmLinks;

const ARM: &str = "armv7a-linux-gnueabihf";
const PAD: &str = ".data\n.balign 16\n.zero 64\n";

fn setup() -> Option<AsmLinks> {
    AsmLinks::ready(&["clang", "llvm-objcopy", "llvm-objdump", "llvm-readelf"], false)
}

/// One word at a time: `(relocation, input word)` against `.data`.
fn words(rows: &[(&str, u32)]) -> String {
    let mut source = ".data\n.balign 16\n.globl words\nwords:\n".to_owned();
    for (at, (kind, word)) in rows.iter().enumerate() {
        source += &format!(".reloc words+{}, {kind}, .data\n.long {word:#x}\n", 4 * at);
    }
    source
}

fn data(t: &AsmLinks) -> Vec<u32> {
    t.tool("llvm-objcopy", &["-O", "binary", "-j", ".data", "out", "data"]);
    std::fs::read(t.path("data")).unwrap().as_chunks::<4>().0.iter().map(|w| u32::from_le_bytes(*w)).collect()
}

#[test]
fn arm_addends_move_with_their_section() {
    let Some(t) = setup() else { return };
    let rows = [
        ("R_ARM_ABS32", 4, 0x44),
        ("R_ARM_ABS12", 0xe59f_1004, 0xe59f_1044),
        ("R_ARM_ABS12", 0xe51f_1048, 0xe51f_1008),
        ("R_ARM_SBREL32", 4, 0x44),
        ("R_ARM_BREL_ADJ", 4, 0x44),
        ("R_ARM_BASE_ABS", 4, 0x44),
        ("R_ARM_ABS32_NOI", 4, 0x44),
        ("R_ARM_REL32_NOI", 4, 0x44),
        ("R_ARM_SBREL31", 0x8000_0004, 0x8000_0044),
        ("R_ARM_GOTOFF12", 0xe59f_1004, 0xe59f_1044),
        ("R_ARM_TLS_LE12", 0xe59f_1004, 0xe59f_1044),
        // `ldc p1, c1, [r0, #4]`: registers and coprocessor survive.
        ("R_ARM_LDC_PC_G0", 0xed90_1101, 0xed90_1111),
        ("R_ARM_LDC_SB_G0", 0xed90_1101, 0xed90_1111),
        ("R_ARM_LDC_SB_G2", 0xed10_1112, 0xed10_1102),
    ];
    let pad = t.obj_for("pad", ARM, &[], PAD);
    let input = t.obj_for("words", ARM, &[], &words(&rows.map(|(kind, word, _)| (kind, word))));
    for flavor in ["ld.bfd", "ld.lld"] {
        t.link_to_ok(&t.bald(flavor), "out", &["-r", &pad, &input], false);
        let got = data(&t);
        for (at, (kind, word, moved)) in rows.iter().enumerate() {
            assert_eq!(got[16 + at], *moved, "{flavor}: {kind} {word:#x} became {:#x}", got[16 + at]);
        }
    }
}

/// An addend that cannot be moved, for want of a field or of room in it, is an
/// error; one that stays where it is passes through.
#[test]
fn an_arm_addend_that_cannot_move_is_refused() {
    let Some(t) = setup() else { return };
    let pad = t.obj_for("pad", ARM, &[], PAD);
    for (kind, word) in [("R_ARM_THM_JUMP6", 0xb100), ("R_ARM_LDC_SB_G0", 0xed90_11ff), ("R_ARM_ABS12", 0xe59f_1fff)] {
        let input = t.obj_for("one", ARM, &[], &words(&[(kind, word)]));
        for flavor in ["ld.bfd", "ld.lld"] {
            t.link_to_ok(&t.bald(flavor), "out", &["-r", &input], false);
            assert_eq!(data(&t), [word], "{flavor}: {kind}");
            t.link_fails(&t.bald(flavor), &["-r", &pad, &input], kind);
        }
    }
}

/// A type that only marks its place keeps no addend there: the section moves,
/// the marked bytes stay and the link succeeds, as with GNU ld.
#[test]
fn arm_markers_without_an_addend_pass_through() {
    let Some(t) = setup() else { return };
    let kinds = [
        "R_ARM_THM_SWI8",
        "R_ARM_TLS_DESCSEQ",
        "R_ARM_GNU_VTENTRY",
        "R_ARM_GNU_VTINHERIT",
        "R_ARM_PRIVATE_0",
        "R_ARM_ME_TOO",
        "R_ARM_THM_TLS_DESCSEQ16",
    ];
    let pad = t.obj_for("pad", ARM, &[], PAD);
    let input = t.obj_for("markers", ARM, &[], &words(&kinds.map(|kind| (kind, 0xe59f_1004))));
    for flavor in ["ld.bfd", "ld.lld"] {
        t.link_to_ok(&t.bald(flavor), "out", &["-r", &pad, &input], false);
        assert_eq!(data(&t)[16..], [0xe59f_1004; 7], "{flavor}");
        let records = t.tool("llvm-readelf", &["-r", "out"]);
        for kind in kinds {
            assert!(records.contains(kind), "{flavor}: {kind} is not in {records}");
        }
    }
}

/// Two functions whose coprocessor loads differ outside the relocated offset
/// are not identical code.
#[test]
fn icf_compares_the_registers_of_arm_coprocessor_loads() {
    let Some(t) = setup() else { return };
    let input = t.obj_for(
        "icf",
        ARM,
        &[],
        ".text\n.globl _start\n_start: bl f1\nbl f2\nbl f3\n\
         .section .text.f1,\"ax\",%progbits\nf1: .reloc f1, R_ARM_LDC_SB_G0, foo\n.inst 0xed901100\nbx lr\n\
         .section .text.f2,\"ax\",%progbits\nf2: .reloc f2, R_ARM_LDC_SB_G0, foo\n.inst 0xed935200\nbx lr\n\
         .section .text.f3,\"ax\",%progbits\nf3: .reloc f3, R_ARM_LDC_SB_G0, foo\n.inst 0xed901100\nbx lr\n\
         .data\n.word 1\n.globl foo\nfoo: .word 2\n",
    );
    t.link_ok(&t.bald("ld.lld"), &["--icf=all", &input]);
    let text = t.tool("llvm-objdump", &["-s", "-j", ".text", "out"]);
    let bytes: String = text
        .lines()
        .filter_map(|l| l.trim().split_once(' '))
        .flat_map(|(_, l)| l.chars().take(35))
        .filter(|c| *c != ' ')
        .collect();
    assert_eq!((bytes.matches("011190ed").count(), bytes.matches("015293ed").count()), (1, 1), "{text}");
}

/// `as --relax` marks what a later `ld --relax` may shorten, with operands in
/// the records: the distance from a call to the load of its address, how
/// often a literal is used and an alignment. They are not section offsets.
#[test]
fn sh4_relaxation_markers_keep_their_operands() {
    let tools = ["sh4-linux-gnu-as", "sh4-linux-gnu-readelf"];
    let Some(t) = AsmLinks::with_tools(&tools) else { return };
    t.write("pad.s", ".text\nnop\nnop\n.balign 32\n");
    t.write(
        "calls.s",
        ".text\n.globl _start\n_start:\n.LU: mov.l .L2,r1\n.uses .LU\njsr @r1\nnop\nrts\nnop\n\
         .balign 4\n.L2: .long f\n.balign 32\n.globl f\nf: rts\nnop\n",
    );
    for name in ["pad", "calls"] {
        t.tool("sh4-linux-gnu-as", &["--relax", &format!("{name}.s"), "-o", &format!("{name}.o")]);
    }
    let markers = |file: &str| -> Vec<String> {
        let mut rows: Vec<String> = t
            .tool("sh4-linux-gnu-readelf", &["-rW", file])
            .lines()
            .filter(|l| ["R_SH_USES", "R_SH_COUNT", "R_SH_ALIGN"].iter().any(|k| l.contains(k)))
            .map(|l| {
                let fields: Vec<&str> = l.split_whitespace().collect();
                format!("{} {}", fields[2], fields[3..].last().unwrap())
            })
            .collect();
        rows.sort();
        rows
    };
    let want = markers("calls.o");
    assert!(want.iter().any(|row| row == "R_SH_COUNT 1") && want.iter().any(|row| row == "R_SH_USES 6"), "{want:?}");
    for args in [&["-m", "shlelf_linux", "-r", "pad.o", "calls.o"][..], &["-m", "shlelf_linux", "-q", "calls.o"]] {
        t.link_to_ok(&t.bald("ld.bfd"), "out", args, false);
        let got = markers("out");
        for row in &want {
            assert!(got.contains(row), "{args:?}: {row} is not in {got:?}");
        }
    }
}
