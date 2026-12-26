#![cfg(target_os = "linux")]

use bald_test_support_base::bald_as;
use bald_test_support_base::elf_tools::available;
use bald_test_support_drivers::{CheckedCommand, uncached, write_fixture};
use bald_test_support_host_tools::skip_unless;
use std::process::Command;

#[test]
fn coldfire_emac_b_preserves_flags_without_masking_a_mac_conflict() {
    skip_unless!(available("llvm-mc"));
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path();
    let src = write_fixture(path.join("cf.s"), ".text\nrts\n");
    let obj = path.join("cf.o");
    Command::new("llvm-mc").args(["-filetype=obj", "-triple=m68k-linux-gnu", "-o"]).arg(&obj).arg(src).checked_output();
    let mut image = std::fs::read(obj).unwrap();
    // ELF32 big-endian e_flags. GNU ld 2.44 carries EMAC_B (0x30)
    // into the output but only MAC and EMAC conflict with each other.
    for (name, flags) in [("mac", 0x12u32), ("emac", 0x23), ("emac_b", 0x32)] {
        image[36..40].copy_from_slice(&flags.to_be_bytes());
        std::fs::write(path.join(name), &image).unwrap();
    }
    let link = |args: &[&str]| {
        uncached(bald_as(path, "ld.bfd")).current_dir(path).args(args).args(["-o", "out"]).output().unwrap()
    };
    for (args, expected) in [(["-r", "mac", "emac_b"], 0x32u32), (["-r", "emac_b", "emac"], 0x33)] {
        let result = link(&args);
        assert!(result.status.success(), "{args:?}: {}", String::from_utf8_lossy(&result.stderr));
        assert_eq!(&std::fs::read(path.join("out")).unwrap()[36..40], &expected.to_be_bytes());
    }
    for args in [["mac", "emac_b", "emac"], ["emac_b", "emac", "mac"]] {
        let result = link(&args);
        assert!(!result.status.success());
        let error = String::from_utf8_lossy(&result.stderr);
        assert!(error.contains("0x12") && error.contains("0x23"), "{args:?}: {error}");
    }
}
