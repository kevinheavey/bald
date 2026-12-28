#![cfg(target_os = "linux")]

use bald_test_support_base::elf_tools::{read_at_va, sym_addr, tools_available};
use bald_test_support_drivers::{bald, llvm_mc_relative, scratch_dir};
use bald_test_support_host_tools::skip_unless;

#[test]
fn rv32_jal_uses_the_expression_before_elf32_truncation() {
    skip_unless!(tools_available(&["llvm-mc", "llvm-nm", "readelf"]), "skipping: missing ELF tools");
    let dir = scratch_dir();
    llvm_mc_relative(&dir, "riscv32", &[], "jump", ".globl _start\n_start: nop\njal bar+4\n");
    for driver in ["ld", "ld.lld"] {
        for (expr, fits) in [("_start-0x100000", true), ("0xfff10000", false), ("_start-0x100002", false)] {
            let def = format!("--defsym=bar={expr}");
            let out = bald(&dir, driver, &["--no-relax", "-Ttext=0x10000", &def, "jump.o", "-o", "out"]);
            let stderr = String::from_utf8_lossy(&out.stderr);
            assert_eq!(out.status.success(), fits, "{driver} {expr}: {stderr}");
            if fits {
                let image = dir.join("out");
                assert_eq!(sym_addr(&image, "bar"), 0xfff1_0000);
                assert_eq!(read_at_va(&image, 0x10004, 4), 0x8000_00ef_u32.to_le_bytes());
            } else {
                assert!(stderr.contains("range"), "{stderr}");
            }
        }
    }
}

#[test]
fn ppc32_prediction_uses_the_untruncated_branch_direction() {
    skip_unless!(tools_available(&["llvm-mc", "readelf"]), "skipping: missing ELF tools");
    let dir = scratch_dir();
    llvm_mc_relative(
        &dir,
        "powerpc",
        &[],
        "hint",
        ".globl _start,bar\n_start: .long 0x41820000,0x41820000\n\
         .reloc 0,R_PPC_REL14_BRTAKEN,bar\n.reloc 4,R_PPC_ADDR14_BRNTAKEN,bar\n",
    );
    for (expr, bit) in [("_start-0x2000", 0), ("0xfffff000", 1 << 21)] {
        std::fs::write(dir.join("s.ld"), format!("SECTIONS {{ .text 0x1000 : {{ *(.text) }} bar = {expr}; }}"))
            .unwrap();
        let out = bald(&dir, "ld", &["-T", "s.ld", "hint.o", "-o", "out"]);
        assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
        let image = dir.join("out");
        assert_eq!(read_at_va(&image, 0x1000, 4), (0x4182_e000_u32 ^ bit).to_be_bytes());
        assert_eq!(read_at_va(&image, 0x1004, 4), (0x41a2_f000_u32 ^ bit).to_be_bytes());
    }
}
