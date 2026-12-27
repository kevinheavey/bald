#![cfg(target_os = "linux")]

use bald_test_support_base::elf_tools::{available, readelf, readelf_stdout};
use bald_test_support_elf::elf_harness::bald_ld;
use std::process::Command;

#[test]
fn gnu_checks_each_isa_only_at_merge_and_can_override_mismatches() {
    if !available("llvm-mc") || !available(readelf()) {
        eprintln!("skipping: need llvm-mc and readelf");
        return;
    }
    let dir = tempfile::tempdir().unwrap();
    let output = dir.path().join("out.o");
    for width in [32, 64] {
        // Write raw tags so the assembler cannot reject or expand the ISA first.
        for (file, ext, stack) in
            [("v", "zve64f1p0", 16), ("l", "zvl128b1p0", 16), ("m", "m2p0", 8), ("zero", "zvl32b1p0", 0)]
        {
            let source = dir.path().join("in.s");
            std::fs::write(
                &source,
                format!(
                    ".text\nret\n.section .riscv.attributes,\"\",@0x70000003\n.byte 65\n.long 1f-.\n\
                 .asciz \"riscv\"\n.byte 1\n.long 1f-.+1\n.byte 4,{stack},5\n.asciz \"rv{width}i2p1_{ext}\"\n1:\n"
                ),
            )
            .unwrap();
            assert!(
                Command::new("llvm-mc")
                    .args([&format!("-triple=riscv{width}"), "-filetype=obj", "-o"])
                    .arg(dir.path().join(file))
                    .arg(source)
                    .status()
                    .unwrap()
                    .success()
            );
        }
        let link = |args: &[&str]| {
            bald_ld().current_dir(dir.path()).args(["-r", "-o"]).arg(&output).args(args).output().unwrap()
        };
        assert!(link(&["l"]).status.success());
        assert!(readelf_stdout(&["-A"], &output).contains("zvl128b"));
        assert!(link(&["--no-warn-mismatch", "zero", "zero"]).status.success());
        assert!(!readelf_stdout(&["-SW"], &output).contains(".riscv.attributes"));
        for (a, b) in [("l", "v"), ("v", "l"), ("m", "v")] {
            let failed = link(&[a, b]);
            assert!(!failed.status.success(), "{width} {a} {b}");
            let allowed = link(&["--no-warn-mismatch", a, b]);
            assert!(allowed.status.success(), "{allowed:?}");
            let tags = readelf_stdout(&["-A"], &output);
            assert!(tags.contains(if a == "m" { "8-bytes" } else { "16-bytes" }), "{tags}");
            assert_eq!(tags.contains(&format!("rv{width}")), a == "m", "{tags}");
        }
    }
}
