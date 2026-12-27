#![cfg(target_os = "linux")]

use bald_test_support_base::elf_core::TestDir;
use bald_test_support_base::elf_tools::{bald_ok, clang_object};
use bald_test_support_host_tools::elf_image::Image;

#[test]
fn s390x_gotent_only_relaxes_enabled_executable_loads() {
    let Some(t) = TestDir::with_tools(&["clang"]) else { return };
    let obj = clang_object(
        &t.path("gotent.s"),
        r#"
.macro literal prefix
.short \prefix
.reloc ., R_390_GOTENT, table+2
.long 0
.endm
.data
table: literal 0xc428
.section .rodata,"a",@progbits
literal 0xc428
.text
.globl _start
_start: lgrl %r2,table@GOTENT
.section .custom,"ax",@progbits
lgrl %r2,table@GOTENT
literal 0xc429
"#,
        &["--target=s390x-linux-gnu"],
    );
    for flavor in ["ld.bfd", "ld.lld"] {
        for relax in [true, false] {
            let path = t.path("image");
            let option = if relax { "--relax" } else { "--no-relax" };
            bald_ok(&path, &["-flavor", flavor, "-static", option], &[&obj]);
            let image = Image::read(&path);
            let table = image.symbol("table");
            let got = image.expect(".got");
            let load = if relax { 0xc020 } else { 0xc428 };
            for (name, offset, opcode) in [
                (".data", 0, 0xc428u16),
                (".rodata", 0, 0xc428),
                (".text", 0, load),
                (".custom", 0, load),
                (".custom", 6, 0xc429),
            ] {
                let section = image.expect(name);
                let bytes = &image.contents(section)[offset..];
                assert_eq!(bytes[..2], opcode.to_be_bytes(), "{flavor} {option} {name}+{offset}");
                // The +2 addend makes the displacement relative to the prefix.
                let delta = i64::from(i32::from_be_bytes(bytes[2..6].try_into().unwrap())) * 2;
                let addr = (section.addr + offset as u64).wrapping_add_signed(delta);
                if opcode == 0xc020 {
                    assert_eq!(addr, table);
                } else {
                    let slot = (addr - got.addr) as usize;
                    assert_eq!(image.contents(got)[slot..slot + 8], table.to_be_bytes());
                }
            }
        }
    }
}
