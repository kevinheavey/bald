//! 32-bit ARM: unaligned data relocations, v7E-M build attributes,
//! overlapping `--section-start`s, BE-8 output and mapping symbols in
//! interworking stubs.

use super::*;

const AS: &str = "arm-linux-gnueabihf-as";

/// The little-endian 32-bit word at `address` in `file`'s section `name`.
fn word_at(f: &Fixture, file: &str, name: &str, address: u64) -> u32 {
    let (start, ..) = f.section(file, name).unwrap();
    let bytes = f.section_bytes(file, name);
    let at = (address - start) as usize;
    u32::from_le_bytes(bytes[at..at + 4].try_into().unwrap())
}

/// Gold PR 12771: on ARM hosts gold read the addends of unaligned
/// `R_ARM_ABS32` (and REL32/ABS16) relocations with aligned loads and hit
/// an internal error; the fix also corrected the ABS16 overflow check.
/// Unaligned fields must get `S + A` (`x + 1`), `S + A - P` and the 16-bit
/// `x + 1`, and `-r` must keep the addends in place (gold's
/// `arm_unaligned_reloc` test).
#[test]
fn pr_12771_unaligned_data_relocations() {
    let Some(f) = Fixture::new(&[AS, "readelf"]) else { return };
    f.gas(
        AS,
        "unaligned",
        "\t.syntax\tunified\n\t.global\t_start\n\t.type\t_start, %function\n\t.text\n_start:\n\tbx\tlr\n\
         \t.size\t_start,.-_start\n\t.section\t.data.0,\"aw\",%progbits\n\t.align\t12\n\t.type\tx, %object\n\
         \t.size\tx, 4\nx:\n\t.word\t1\n\t.section\t.data.1,\"aw\",%progbits\n\t.align\t12\n\
         \t.global\tpadding\npadding:\n\t.byte\t0\n\t.global\tabs32\nabs32:\n\t.word\tx + 1\n\
         \t.global\trel32\nrel32:\n\t.word\tx + 1 - .\n\t.global\tabs16\nabs16:\n\t.short\tx + 1\n\t.short\t0\n",
        &[],
    );
    // Keep x within ABS16 range, as gold's test layout does.
    f.write("low.t", "SECTIONS { . = 0x8000; .text : { *(.text) } . = 0x9000; .data : { *(.data.0) *(.data.1) } }\n");
    f.gold_ok(&["-T", "low.t", "-o", "unaligned", "unaligned.o"]);
    let symbol = |name: &str| f.symbol("unaligned", name).unwrap_or_else(|| panic!("no {name}"));
    let x = symbol("x");
    assert_eq!(symbol("abs32") % 4, 1, "the fields must be unaligned");
    assert_eq!(u64::from(word_at(&f, "unaligned", ".data", symbol("abs32"))), x + 1, "R_ARM_ABS32");
    assert_eq!(
        word_at(&f, "unaligned", ".data", symbol("rel32")),
        (x + 1).wrapping_sub(symbol("rel32")) as u32,
        "R_ARM_REL32"
    );
    assert_eq!(word_at(&f, "unaligned", ".data", symbol("abs16")) & 0xffff, (x + 1) as u32 & 0xffff, "R_ARM_ABS16");
    f.gold_ok(&["-r", "-o", "partial.o", "unaligned.o"]);
    let relocs = f.readelf(&["-r"], "partial.o");
    for kind in ["R_ARM_ABS32", "R_ARM_REL32", "R_ARM_ABS16"] {
        assert!(relocs.contains(kind), "{kind}:\n{relocs}");
    }
    let bytes = f.section_bytes("partial.o", ".data.1");
    assert_eq!(&bytes[1..11], &[1, 0, 0, 0, 1, 0, 0, 0, 1, 0], "-r must keep the in-place addends");
}

/// Gold PR 12826: gold rejected Cortex-M4 objects ("unknown CPU
/// architecture") because `Tag_CPU_arch` v7E-M equalled its
/// `MAX_TAG_CPU_ARCH` bound. Two armv7e-m objects must link and keep
/// `Tag_CPU_arch: v7E-M` (gold's `pr12826` test).
#[test]
fn pr_12826_armv7e_m_attributes_merge() {
    let Some(f) = Fixture::new(&[AS, "readelf"]) else { return };
    for name in ["f1", "f2"] {
        f.gas(
            AS,
            name,
            &format!(
                "\t.syntax unified\n\t.arch armv7e-m\n\t.thumb\n\t.text\n\t.align\t2\n\t.global\t{name}\n\
                 \t.thumb\n\t.thumb_func\n\t.type\t{name}, %function\n{name}:\n\tmovs\tr0, #0\n\tbx\tlr\n\
                 \t.size\t{name}, .-{name}\n"
            ),
            &[],
        );
    }
    f.gold_ok(&["-shared", "-o", "pr12826.so", "f1.o", "f2.o"]);
    let attributes = f.readelf(&["-A"], "pr12826.so");
    assert!(attributes.contains("Tag_CPU_arch: v7E-M"), "{attributes}");
}

/// Gold PR 13204: two `--section-start`s with the same address hit an
/// internal error in `segment_precedes`. The overlap must be reported
/// cleanly (GNU ld and fixed gold reject it).
#[test]
fn pr_13204_two_sections_started_at_one_address() {
    let Some(f) = Fixture::new(&[AS]) else { return };
    f.gas(AS, "tmp", "\t.section sect1, \"ax\"\nfoo:\n\tbx lr\n\n\t.section sect2, \"ax\"\nbar:\n\tbx lr\n", &[]);
    let out = f.gold(&["tmp.o", "-o", "tmp", "--section-start", "sect1=0x1000", "--section-start", "sect2=0x1000"]);
    rejected(&out, "two sections at one --section-start address");
}

/// Gold PR 13213: gold could only write BE-32 big-endian ARM images. With
/// `--be8` the instructions must be byte-reversed to little-endian (ARM
/// words and Thumb halfwords) while data stays big-endian, and the ELF
/// header must say BE8, as GNU ld writes.
#[test]
fn pr_13213_be8_output_reverses_instructions_only() {
    let Some(f) = Fixture::new(&[AS, "readelf"]) else { return };
    f.gas(
        AS,
        "be8",
        "\t.syntax unified\n\t.arch armv7-a\n\t.text\n\t.arm\n\t.globl _start\n_start:\n\tmov r0, #1\n\
         \tblx thumbfn\n\tbx lr\n\t.thumb\n\t.type thumbfn, %function\n\t.thumb_func\nthumbfn:\n\
         \tmovs r0, #2\n\tbx lr\n\t.data\n\t.word 0x11223344\n",
        &["-EB"],
    );
    f.gold_ok(&["--be8", "-o", "be8", "be8.o"]);
    // mov r0,#1; blx thumbfn; bx lr (ARM, little-endian words), then
    // movs r0,#2; bx lr (Thumb, little-endian halfwords).
    let code = [0x01, 0x00, 0xa0, 0xe3, 0x00, 0x00, 0x00, 0xfa, 0x1e, 0xff, 0x2f, 0xe1, 0x02, 0x20, 0x70, 0x47];
    assert_eq!(f.section_bytes("be8", ".text"), code);
    assert_eq!(f.section_bytes("be8", ".data"), [0x11, 0x22, 0x33, 0x44]);
    let header = f.readelf(&["-h"], "be8");
    assert!(header.contains("big endian") && header.contains("BE8"), "{header}");
}

/// The PR 13214 reproducer: a Thumb `bl` to an ARM function too far away
/// for a direct `blx`, linked with the sections at `sect1` and `sect2`.
fn far_interworking_call(f: &Fixture, sect1: &str) {
    f.gas(
        AS,
        "tmp",
        "\t.syntax unified\n\t.thumb\n\t.section sect1, \"ax\"\n\t.globl _start\n_start:\n\tbl bar\n\n\
         \t.section sect2, \"ax\"\n\t.globl bar\n\t.arm\nbar:\n\tbx lr\n",
        &["-march=armv5t"],
    );
    let start = format!("sect1={sect1}");
    f.gold_ok(&["tmp.o", "-o", "tmp", "--section-start", start.as_str(), "--section-start", "sect2=0x04000000"]);
}

/// Check that every stub byte after `_start`'s `bl` is covered by a
/// mapping symbol, and that the stub has `$a` and `$d` ones.
fn assert_stub_mapping_symbols(f: &Fixture) {
    let start = f.symbol("tmp", "_start").unwrap();
    let (_, _, size) = f.section("tmp", "sect1").unwrap();
    let symbols = f.readelf(&["-s"], "tmp");
    let maps: Vec<(u64, &str)> = symbols
        .lines()
        .filter_map(|line| {
            let fields: Vec<&str> = line.split_whitespace().collect();
            let name = *fields.get(7)?;
            matches!(name, "$a" | "$t" | "$d").then(|| (u64::from_str_radix(fields[1], 16).unwrap(), name))
        })
        .filter(|&(address, _)| (start..start + size).contains(&address))
        .collect();
    let stub = |kind: &str| maps.iter().any(|&(address, name)| name == kind && address >= start + 4);
    assert!(stub("$a"), "no $a for the ARM part of the stub: {maps:x?}\n{symbols}");
    assert!(stub("$d"), "no $d for the stub's literal: {maps:x?}\n{symbols}");
}

/// Gold PR 13214: the Thumb-to-ARM long-branch stubs gold adds had no
/// mapping symbols, so disassemblers decoded their ARM code and literal
/// word as Thumb. The stub must carry `$a` and `$d` (and `$t` for a Thumb
/// part), as GNU ld's veneers do.
#[test]
fn pr_13214_stubs_have_mapping_symbols() {
    let Some(f) = Fixture::new(&[AS, "readelf"]) else { return };
    far_interworking_call(&f, "0x20000");
    assert_stub_mapping_symbols(&f);
}

/// Gold PR 13214 with the report's own addresses: `sect1` at 0x1000,
/// below the default ARM image base, which GNU ld and gold accept.
#[test]
#[ignore = "Bald has this bug (gold PR 13214): Bald rejects the PR 13214 command line: the ld.gold personality refuses --section-start below the image base (lld style)"]
fn pr_13214_stubs_have_mapping_symbols_at_report_addresses() {
    let Some(f) = Fixture::new(&[AS, "readelf"]) else { return };
    far_interworking_call(&f, "0x1000");
    assert_stub_mapping_symbols(&f);
}
