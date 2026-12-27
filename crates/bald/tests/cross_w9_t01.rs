#![cfg(target_os = "linux")]

use bald_test_support_host_tools::asm_links::AsmLinks;

/// Both mov.w instructions load the same word. GAS leaves the named target's
/// addend in the first instruction but fully resolves the section reference.
#[test]
fn sh4_named_and_section_word_loads() {
    let Some(t) = AsmLinks::with_tools(&["clang", "sh4-linux-gnu-as", "sh4-linux-gnu-objcopy"]) else { return };
    t.write(
        "pool.s",
        ".text
         .global _start
         _start: mov.w _start+12,r4
         mov.w .Lpool,r5
         mov #1,r3
         trapa #0x10
         .space 4
         .Lpool: .word 37,39,43
         ",
    );
    let ld = t.bald("ld.bfd");
    for endian in ["--little", "--big"] {
        t.tool("sh4-linux-gnu-as", &["--relax", endian, "pool.s", "-o", "pool.o"]);
        t.link_to_ok(&ld, "one.o", &["-r", "pool.o"], false);
        t.link_to_ok(&ld, "two.o", &["-r", "one.o"], false);
        for input in ["pool.o", "one.o", "two.o"] {
            t.link_to_ok(&ld, "out", &[input], false);
            t.tool("sh4-linux-gnu-objcopy", &["-O", "binary", "-j", ".text", "out", "text"]);
            let text = std::fs::read(t.path("text")).unwrap();
            let word = if endian == "--big" { u16::from_be_bytes } else { u16::from_le_bytes };
            // mov.w addresses PC + 4 + 2 * disp8, without rounding down the PC.
            assert_eq!((word([text[0], text[1]]), word([text[2], text[3]])), (0x9404, 0x9503), "{endian} {input}");
        }
    }
}
