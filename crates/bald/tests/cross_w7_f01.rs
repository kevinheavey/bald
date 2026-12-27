#![cfg(target_os = "linux")]

use bald_test_support_base::elf_core::TestDir;
use bald_test_support_base::elf_tools::{bald_ok, clang_object};
use bald_test_support_host_tools::elf_image::Image;

#[test]
fn s390x_debug_ldo_stays_module_relative() {
    let Some(t) = TestDir::with_tools(&["clang"]) else { return };
    let obj = clang_object(
        &t.path("offsets.s"),
        r#"
.section .tbss,"awT",@nobits
.zero 8
a: .zero 8
.macro offsets
.reloc ., R_390_TLS_LDO32, a-9
.long 0
.reloc ., R_390_TLS_LDO64, a+8
.quad 0
.endm
.section .data.rel.ro,"aw",@progbits
offsets
.section .debug_info,"",@progbits
offsets
"#,
        &["--target=s390x-linux-gnu"],
    );
    for flavor in ["ld.bfd", "ld.lld"] {
        for mode in ["-no-pie", "-pie", "-shared"] {
            let path = t.path("image");
            bald_ok(&path, &["-flavor", flavor, mode, "-e", "0"], &[&obj]);
            let image = Image::read(&path);
            let offsets = |name| {
                let data = image.contents(image.expect(name));
                (i32::from_be_bytes(data[..4].try_into().unwrap()), i64::from_be_bytes(data[4..].try_into().unwrap()))
            };
            // The expressions straddle the 16-byte TLS block. Only live
            // executable offsets move from the start of the block to TP.
            let live = if mode == "-shared" { (-1, 16) } else { (-17, 0) };
            assert_eq!(offsets(".data.rel.ro"), live, "{flavor} {mode}");
            assert_eq!(offsets(".debug_info"), (-1, 16), "{flavor} {mode}");
        }
    }
}
