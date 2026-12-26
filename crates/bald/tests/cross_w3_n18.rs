//! SPARC V9 GOTDATA_OP at the two ends of the signed 33-bit displacement.
#![cfg(not(windows))]

use bald_test_support_gold::Fixture;

#[test]
fn gotdata_addend_brings_target_into_reach() {
    let Some(f) = Fixture::new(&["sparc64-linux-gnu-as", "readelf"]) else { return };
    // Put the symbol one byte out of range, then pull the referenced
    // byte back to the last representable displacement on each side.
    let near = 0x40_0000_u64;
    let far = near + (1 << 32);
    for (got, data, addend, byte) in [(near, far - 1, -1_i64, 22), (far, near - 2, 1, 42)] {
        f.write(
            "probe.s",
            &format!(
                ".text\n.global _start,target\n_start:\n\
                 sethi %gdop_hix22(target{addend:+}),%g1\n\
                 xor %g1,%gdop_lox10(target{addend:+}),%g1\n\
                 ldx [%l7+%g1],%g1,%gdop(target{addend:+})\n\
                 .section .rodata,\"a\"\n.byte 22\ntarget: .byte 41,42\n"
            ),
        );
        f.run_ok("sparc64-linux-gnu-as", &["-64", "-Av9", "probe.s", "-o", "probe.o"]);
        let slots = format!(".got {got:#x} : {{ *(.got) }}");
        let bytes = format!(".rodata {data:#x} : {{ *(.rodata) }}");
        let (first, second) = if got < data { (slots, bytes) } else { (bytes, slots) };
        f.write("probe.ld", &format!("SECTIONS {{ .text 0x200000 : {{ *(.text) }} {first} {second} }}"));
        f.bfd_ok(&["-m", "elf64_sparc", "-T", "probe.ld", "probe.o", "-o", "probe"]);
        let code = f.section_bytes("probe", ".text");
        let word = |at| u32::from_be_bytes(code[at..at + 4].try_into().unwrap());
        assert_eq!(word(8), 0x8205_c001); // add %l7, %g1, %g1
        let high = i64::from((word(0) & 0x3f_ffff) << 10);
        let low = i64::from((word(4) as i32) << 19 >> 19);
        assert_eq!(f.section("probe", ".got").unwrap().0, got);
        let address = got.wrapping_add_signed(high ^ low);
        assert_eq!(address, f.symbol("probe", "target").unwrap().wrapping_add_signed(addend));
        assert_eq!(f.section_bytes("probe", ".rodata")[(address - data) as usize], byte);
    }
}
