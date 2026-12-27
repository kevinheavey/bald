#![cfg(target_os = "linux")]

use bald_test_support_base::bald_as;
use bald_test_support_base::elf_tools::available;
use bald_test_support_drivers::{CheckedCommand, uncached, write_fixture};
use bald_test_support_host_tools::skip_unless;
use std::process::Command;

#[test]
fn coldfire_float_changes_compatibility_without_promoting_isa() {
    skip_unless!(available("llvm-mc"));
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path();
    let src = write_fixture(path.join("cf.s"), ".text\nnop\n");
    let obj = path.join("cf.o");
    Command::new("llvm-mc").args(["-filetype=obj", "-triple=m68k-linux-gnu", "-o"]).arg(&obj).arg(src).checked_output();
    let mut image = std::fs::read(obj).unwrap();
    // GNU as 2.44 sets the same ELF32 e_flags for nop and fmove.d under -misaa -mfloat.
    for (name, flags) in [("a", 2u32), ("fp", 0x8042), ("nodiv_fp", 0x8041), ("ap", 3), ("b", 5), ("c", 6), ("cn", 7)] {
        image[36..40].copy_from_slice(&flags.to_be_bytes());
        std::fs::write(path.join(name), &image).unwrap();
    }
    let ld = bald_as(path, "ld.bfd");
    for mode in [&["-r"][..], &["-e", "0"]] {
        for (inputs, expected) in [
            (&["fp", "c"][..], None),
            (&["c", "fp"], None),
            (&["ap", "fp"], None),
            (&["nodiv_fp", "cn"], None),
            (&["fp", "a", "ap"], None),
            (&["a", "c"], Some(6u32)),
            (&["fp", "a"], Some(0x8042)),
            (&["a", "fp", "b"], Some(0x8045)),
        ] {
            let result = uncached(&ld)
                .current_dir(path)
                .args(["-m", "m68kelf"])
                .args(mode)
                .args(inputs)
                .args(["-o", "out"])
                .output()
                .unwrap();
            let error = String::from_utf8_lossy(&result.stderr);
            assert_eq!(result.status.success(), expected.is_some(), "{mode:?} {inputs:?}: {error}");
            if let Some(flags) = expected {
                assert_eq!(&std::fs::read(path.join("out")).unwrap()[36..40], &flags.to_be_bytes());
            } else {
                assert!(error.contains("m68k processor variants"), "{error}");
            }
        }
    }
}
