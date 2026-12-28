#![cfg(target_os = "linux")]

use bald_test_support_host_tools::asm_links::AsmLinks;

#[test]
fn sh4_partial_rebases_only_separate_pool_displacements() {
    let Some(t) = AsmLinks::with_tools(&["clang", "sh4-linux-gnu-as", "sh4-linux-gnu-objcopy"]) else { return };
    t.write("pad.s", ".text\n.long 0\n.section .pool,\"a\"\n.long 99\n");
    t.write(
        "loads.s",
        ".text
         mov.l .Lpool+4,r5
         mov.w .Lpool,r4
         mov.w .Llocal,r6
         .short 0x89ff
         .reloc .-2,R_SH_DIR8WPN,.pool
         .Llocal: .word 37
         .section .pool,\"a\"
         .balign 4
         .Lpool: .long 37,39
         ",
    );
    let ld = t.bald("ld.bfd");
    for endian in ["--little", "--big"] {
        for name in ["pad", "loads"] {
            t.tool("sh4-linux-gnu-as", &["--relax", endian, &format!("{name}.s"), "-o", &format!("{name}.o")]);
        }
        t.link_to_ok(&ld, "one.o", &["-r", "pad.o", "loads.o"], false);
        t.link_to_ok(&ld, "two.o", &["-r", "pad.o", "one.o"], false);
        t.tool("sh4-linux-gnu-objcopy", &["-O", "binary", "-j", ".text", "two.o", "text"]);
        let text = std::fs::read(t.path("text")).unwrap();
        let word = if endian == "--big" { u16::from_be_bytes } else { u16::from_le_bytes };
        // Eight bytes move the pool by two longs or four words. GAS already
        // resolved the third load. The signed branch starts at minus one.
        let got = [8, 10, 12, 14].map(|i| word([text[i], text[i + 1]]));
        assert_eq!(got, [0xd503, 0x9404, 0x9600, 0x8903], "{endian}");
    }
}

#[test]
fn sh4_partial_checks_scaled_field_boundaries() {
    let Some(t) = AsmLinks::with_tools(&["clang", "sh4-linux-gnu-as", "sh4-linux-gnu-objcopy"]) else { return };
    for endian in ["--little", "--big"] {
        for (rtype, insn, scale) in [("DIR8WPL", 0xd4fe, 4), ("DIR8WPZ", 0x94fe, 2), ("DIR8WPN", 0x897e, 2)] {
            t.write(
                "load.s",
                &format!(".text\n.short {insn}\n.reloc .-2,R_SH_{rtype},.pool\n.section .pool,\"a\"\n.byte 0\n"),
            );
            t.tool("sh4-linux-gnu-as", &[endian, "load.s", "-o", "load.o"]);
            for size in [scale, scale - 1, 2 * scale] {
                t.write("pad.s", &format!(".section .pool,\"a\"\n.space {size}\n"));
                t.tool("sh4-linux-gnu-as", &[endian, "pad.s", "-o", "pad.o"]);
                for driver in ["ld.bfd", "ld.lld"] {
                    let ld = t.bald(driver);
                    let args = ["-r", "pad.o", "load.o"];
                    if size != scale {
                        t.link_fails(&ld, &args, rtype);
                        continue;
                    }
                    t.link_to_ok(&ld, "partial.o", &args, false);
                    t.tool("sh4-linux-gnu-objcopy", &["-O", "binary", "-j", ".text", "partial.o", "text"]);
                    let bytes = std::fs::read(t.path("text")).unwrap();
                    let word = if endian == "--big" { u16::from_be_bytes } else { u16::from_le_bytes };
                    assert_eq!(word([bytes[0], bytes[1]]), insn + 1, "{driver} {rtype} {endian}");
                }
            }
        }
    }
}
