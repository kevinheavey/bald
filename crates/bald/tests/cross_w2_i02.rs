#![cfg(target_os = "linux")]

use bald_test_support_gold::Fixture;

// The same SIB base bits (101) mean %ebp with mod 10 and no base with mod 00.
// Keep a plain GOT32 load alongside GOT32X so both paths must agree on the slot.
#[test]
fn i386_got_sib_base_depends_on_modrm() {
    let Some(f) = Fixture::native(&["as", "readelf"]) else { return };
    f.asm32(
        "based",
        ".globl _start, foo
_start:
 .byte 0x8b, 0xb5
 .reloc ., R_386_GOT32X, foo
 .long 0
 .byte 0x8b, 0x8c, 0x05
 .reloc ., R_386_GOT32X, foo
 .long 0
 .byte 0x8b, 0x94, 0x05
 .reloc ., R_386_GOT32, foo
 .long 0
 .long _GLOBAL_OFFSET_TABLE_
.data
foo: .long 42
",
    );
    f.asm32(
        "free",
        ".globl _start
_start:
 mov foo@GOT(,%eax,4), %ecx
.data
foo: .long 42
",
    );
    for flavor in ["ld.bfd", "ld.lld"] {
        let link =
            |mode, obj| f.command(f.bald(flavor)).args(["-m", "elf_i386", mode, obj, "-o", "out"]).output().unwrap();
        for mode in ["-no-pie", "-pie"] {
            let result = link(mode, "based.o");
            assert!(result.status.success(), "{flavor} {mode}: {}", String::from_utf8_lossy(&result.stderr));
            let text = f.section_bytes("out", ".text");
            let base = f.symbol("out", "_GLOBAL_OFFSET_TABLE_").unwrap() as u32;
            let slot = f.section("out", ".got").unwrap().0 as u32;
            let foo = f.symbol("out", "foo").unwrap() as u32;
            assert_eq!(f.section_bytes("out", ".got"), foo.to_le_bytes());
            let disp = slot.wrapping_sub(base).to_le_bytes();
            assert_eq!(&text[6..9], &[0x8b, 0x8c, 0x05]);
            assert_eq!(&text[9..13], &disp);
            assert_eq!(&text[13..16], &[0x8b, 0x94, 0x05]);
            assert_eq!(&text[16..20], &disp);
            let (op, value) = match (flavor, mode) {
                ("ld.bfd", "-pie") => ([0x8d, 0xb5], foo.wrapping_sub(base)),
                ("ld.bfd", _) => ([0xc7, 0xc6], foo),
                _ => ([0x8b, 0xb5], slot.wrapping_sub(base)),
            };
            assert_eq!(&text[..2], &op);
            assert_eq!(&text[2..6], &value.to_le_bytes());
        }
        assert!(link("-no-pie", "free.o").status.success());
        let slot = f.section("out", ".got").unwrap().0 as u32;
        assert_eq!(&f.section_bytes("out", ".text")[3..7], &slot.to_le_bytes());
        let result = link("-pie", "free.o");
        assert!(!result.status.success());
        assert!(String::from_utf8_lossy(&result.stderr).contains("without a base register"));
    }
}
