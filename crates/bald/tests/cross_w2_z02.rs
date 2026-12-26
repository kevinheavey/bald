#![cfg(target_os = "linux")]

use bald_test_support_base::bald_executable;
use bald_test_support_base::elf_core::TestDir;
use bald_test_support_base::elf_tools::{clang_object, read_at_va, readelf, sym_addr};
use std::process::Command;

#[test]
fn weak_larl_pie_keeps_the_address_independent_of_load_bias() {
    let Some(t) = TestDir::requiring(&["clang", readelf()], "clang and readelf required for s390x LARL") else {
        return;
    };
    let obj = clang_object(
        &t.path("address.s"),
        ".text\n.weak w\n.hidden w\n.globl _start\n_start:\n\
         larl %r5,w+4\nlarl %r6,w@PLT-2\n",
        &["--target=s390x-linux-gnu"],
    );
    let image = t.path("pie");
    for flavor in ["ld.bfd", "ld.lld"] {
        let out = Command::new(bald_executable())
            .args(["--flavor", flavor, "--no-fork", "-static", "-pie", "--no-dynamic-linker", "-o"])
            .arg(&image)
            .arg(&obj)
            .output()
            .unwrap();
        assert!(out.status.success(), "{out:?}");
        // LAY %r5,4 and LAY %r6,-2 use no base or index register.
        assert_eq!(
            read_at_va(&image, sym_addr(&image, "_start"), 12),
            [0xe3, 0x50, 0, 4, 0, 0x71, 0xe3, 0x60, 0x0f, 0xfe, 0xff, 0x71],
            "{flavor}"
        );
    }
}

#[test]
fn weak_plt_larl_does_not_truncate_odd_or_unreachable_addresses() {
    let Some(t) = TestDir::requiring(&["clang"], "clang required for s390x LARL") else {
        return;
    };
    // Explicit RELA bypasses assembler checks. The field starts at PC + 2.
    for (value, diagnostic) in [(3_i64, "misaligned"), (1 << 33, "out of range")] {
        let obj = clang_object(
            &t.path("field.s"),
            &format!(
                ".text\n.weak w\n.hidden w\n.globl _start\n_start:\n\
                 .reloc .+2,R_390_PLT32DBL,w+{}\nlarl %r5,0\n",
                value + 2
            ),
            &["--target=s390x-linux-gnu"],
        );
        for flavor in ["ld.bfd", "ld.lld"] {
            let out = Command::new(bald_executable())
                .args(["--flavor", flavor, "--no-fork", "-static", "-o"])
                .arg(t.path("fixed"))
                .arg(&obj)
                .output()
                .unwrap();
            assert!(!out.status.success(), "{flavor} accepted {value}");
            assert!(String::from_utf8_lossy(&out.stderr).contains(diagnostic), "{out:?}");
        }
    }
}
