//! ARM: PLT mapping symbols and unaligned data relocations in `-r` links.

use super::*;

/// Gold PR 13321 (and its duplicate PR 13322): gold emitted no mapping
/// symbol for the PLT, so `objdump -d` showed the ARM PLT code of a Thumb
/// shared library as `.word` data. The PLT must start with a `$a` (or
/// `$t`) mapping symbol, so the header disassembles as instructions.
#[test]
fn pr_13321_arm_plt_has_mapping_symbol() {
    let Some(f) = Fixture::new(&["arm-linux-gnueabihf-gcc"]) else { return };
    let src = "#include <stdio.h>\nvoid foo() {\n  printf(\"foo\\n\");\n}\n";
    f.cc("arm-linux-gnueabihf-gcc", "test.c", src, &["-mthumb", "-fPIC", "-Os", "-march=armv7-a+fp"]);
    f.driver_link_ok("arm-linux-gnueabihf-gcc", &["-shared", "test.o", "-o", "test.so"]);
    let (plt, _, _) = f.section("test.so", ".plt").expect("no .plt");
    let symbols = f.readelf(&["-s"], "test.so");
    let mapped = symbols.lines().any(|line| {
        let fields: Vec<&str> = line.split_whitespace().collect();
        fields.len() >= 8 && matches!(fields[7], "$a" | "$t") && u64::from_str_radix(fields[1], 16).ok() == Some(plt)
    });
    assert!(mapped, "no mapping symbol at .plt {plt:#x}:\n{symbols}");
}

/// The gold testsuite's `arm_unaligned_reloc.s`: R_ARM_ABS32, R_ARM_REL32
/// and R_ARM_ABS16 at odd offsets of `.data.1`, against `x` in `.data.0`.
const UNALIGNED: &str = "\t.syntax unified\n\t.global _start\n\t.type _start, %function\n\t.text\n_start:\n\tbx lr\n\
\t.size _start,.-_start\n\t.section .data.0,\"aw\",%progbits\n\t.align 12\n\t.type x, %object\n\t.size x, 4\nx:\n\t.word 1\n\
\t.section .data.1,\"aw\",%progbits\n\t.align 12\n\t.global padding\n\t.type padding, %object\n\t.size padding, 1\npadding:\n\t.byte 0\n\
\t.global abs32\n\t.type abs32, %object\n\t.size abs32, 4\nabs32:\n\t.word x + 1\n\
\t.global rel32\n\t.type rel32, %object\n\t.size rel32, 4\nrel32:\n\t.word x + 1 - .\n\
\t.global abs16\n\t.type abs16, %object\n\t.size abs16, 2\nabs16:\n\t.short x + 1\n\t.short 0\n";

/// Gold PR 13362: `ld -r` on ARM wrote the in-place addends of unaligned
/// data relocations with aligned accesses (a bus error on ARMv4/v5), as
/// `arm_unaligned_reloc_r` checks. Linking two copies with `-r`, every
/// unaligned addend must be rebased on its section symbol: 1 for the first
/// copy, 0x1001 for the second (its `.data.0` lands at 0x1000).
#[test]
fn pr_13362_arm_relocatable_unaligned_addends() {
    let Some(f) = Fixture::new(&["arm-linux-gnueabihf-as"]) else { return };
    f.gas("arm-linux-gnueabihf-as", "a", UNALIGNED, &[]);
    let second = UNALIGNED
        .replace("_start", "start2")
        .replace("x, ", "y, ")
        .replace("\nx:", "\ny:")
        .replace("x + 1", "y + 1")
        .replace("padding", "padding2")
        .replace("abs32", "abs32b")
        .replace("rel32", "rel32b")
        .replace("abs16", "abs16b");
    f.gas("arm-linux-gnueabihf-as", "b", &second, &[]);
    f.gold_ok(&["-r", "a.o", "b.o", "-o", "r.o"]);
    let data = f.section_bytes("r.o", ".data.1");
    let word = |at: usize| u32::from_le_bytes(data[at..at + 4].try_into().unwrap());
    let half = |at: usize| u16::from_le_bytes(data[at..at + 2].try_into().unwrap());
    assert_eq!((word(1), word(5), half(9)), (1, 1, 1), "first copy");
    assert_eq!((word(0x1001), word(0x1005), half(0x1009)), (0x1001, 0x1001, 0x1001), "second copy");
    let relocs = f.readelf(&["-r"], "r.o");
    for (offset, kind) in [("00000001", "R_ARM_ABS32"), ("00000005", "R_ARM_REL32"), ("00000009", "R_ARM_ABS16")] {
        for offset in [offset.to_string(), format!("0000100{}", &offset[7..])] {
            let line =
                relocs.lines().find(|line| line.starts_with(&offset)).unwrap_or_else(|| panic!("{offset}:\n{relocs}"));
            assert!(line.contains(kind) && line.trim_end().ends_with(".data.0"), "{line}");
        }
    }
}
